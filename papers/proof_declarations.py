"""Read named declarations and their source lines for the book and referee packet."""

import re


ROCQ_LIBRARIES = {"rocq": "Bookmark", "rocq/continuation": "Continuation",
                  "rocq/dense": "Dense", "rocq/board": "Board"}
IDENTIFIER = r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*"
DECLARATION = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:noncomputable |protected |unsafe |partial |local |scoped )*"
    rf"(?:abbrev|axiom|class|def|inductive|lemma|opaque|structure|theorem)\s+({IDENTIFIER})(?=[\s:({{\[]|$)"
)
SCOPE = re.compile(rf"^(?:noncomputable )?(namespace|section|end)(?:\s+({IDENTIFIER}))?\s*$")
LEAN_TOKEN = re.compile(r'/-|--[^\n]*|"(?:[^"\\\n]|\\.)*"')
BLOCK_COMMENT_TOKEN = re.compile(r"/-|-/")
ROCQ_TOKEN = re.compile(r'\(\*|\*\)|"(?:[^"]|"")*"')
ROCQ_BLOCK_TOKEN = re.compile(r'\(\*|\*\)')
ROCQ_DECLARATION = re.compile(r"^[ \t]*(?:Theorem|Lemma|Definition|Record|Example|Corollary|Fixpoint|Inductive)\s+(\w+)\b")


def code_lines(source, tokens, block_tokens, opening, closing):
    """Remove nested comments, preserving declaration line numbers."""
    depth = 0
    for line in source.split("\n"):
        cursor = 0
        visible = []
        while cursor < len(line):
            token = (block_tokens if depth else tokens).search(line, cursor)
            if not depth:
                visible.append(line[cursor:token.start()] if token else line[cursor:])
            if not token or token[0].startswith("--"):
                break
            cursor = token.end()
            if token[0] == opening:
                depth += 1
                visible.append(" ")
            elif token[0] == closing:
                depth -= 1
            else:
                visible.append(token[0])
        yield "".join(visible)


def declaration_lines(source):
    scopes = []
    declarations = {}
    for line_number, line in enumerate(code_lines(source, LEAN_TOKEN, BLOCK_COMMENT_TOKEN, "/-", "-/"), 1):
        scope = SCOPE.fullmatch(line)
        if scope:
            command, name = scope.groups()
            if command == "end":
                if not scopes:
                    raise ValueError(f"Could not identify the Lean scope at line {line_number}")
                scopes.pop()
            else:
                scopes.append(name if command == "namespace" else None)
        declaration = DECLARATION.match(line)
        if declaration:
            name = declaration[1]
            if name.startswith("_root_."):
                qualified = name.removeprefix("_root_.")
            else:
                qualified = ".".join(part for part in [*scopes, name] if part)
            declarations[qualified] = line_number
    return declarations


def rocq_declaration_lines(module, source):
    lines = code_lines(source, ROCQ_TOKEN, ROCQ_BLOCK_TOKEN, "(*", "*)")
    return {f"{module}.{match[1]}": n for n, line in enumerate(lines, 1)
            if (match := ROCQ_DECLARATION.match(line))}
