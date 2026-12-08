# Landfall

Draw a circle with 24 marks numbered 0 to 23. I start at 4, take two forward steps, pass 0 once, and stop at 8. You know I walked 28 spaces. Can you tell whether my steps were equal? Before I walk again, you can ask me to leave one more mark. When should I leave it?

*Landfall* is a book of seven papers about what someone else can work out from the marks you leave. You can try the examples with a pencil and a partner.

**[Read the book (PDF)](papers/book/LANDFALL.pdf)** · [Read the introduction](papers/book/introduction.md) · [Choose a paper](papers/book/prerequisites.md)

## Which ruler fits the walk?

Eve starts at 1. On each step she multiplies by three halves and halves the product if it reaches or exceeds 2. Alice makes a ruler for the walk. She puts zero at 1 and chooses readings between zero and one turn that never decrease as the numbers increase toward 2. Dido saves the advance Alice’s ruler gives the first step. For each step she has chosen to check, she compares its advance with the one she saved, counting a full turn whenever Eve halves. [Dramatis personae](papers/coordination/dramatis-personae.md)

On a logarithmic ruler each of Eve’s steps advances the same irrational fraction of a turn. If every open arc of the circle contains the start of a checked step, the logarithmic ruler is the only one that passes. If the checks miss a whole arc, Alice can bend the ruler and still pass every one. The project began with the question of what ruler the arithmetic of a floating-point word already supplies. [The proof in *There and Back Again*](papers/there-and-back-again/THERE-AND-BACK-AGAIN.md#recognition-theorem) · [Adam, *Landfall*](https://adampunk.com/documents/landfall.pdf)

In *When to Tack*, your partner gives you two views of a ring of lights. Cover one light in the second view. Which turns still fit what you can see? You can trace the hoops or try the same turns in Python. [Deal the hoops](papers/when-to-tack/README.md#deal-the-hoops)

## Check a proof

Dido bookmarks two of Eve’s halving arrivals. She wants to name the one where an evenly spaced ruler differs more from the logarithmic ruler. Two theorem provers, Lean and Rocq, check that whenever her reports give her a winner, she names the right bookmark. Lean also checks that if she keeps listening, she eventually gets a winner for any two distinct halving arrivals on this walk. The library guide pairs each promise with its proof. [Guide to the library](papers/book/library.md)

### Reproduce the Lean passes

The guide gives the commands to build the library, inspect the assumptions, and replay the proofs. The reviewer clients let you run the checks for individual boards in Lean and Rocq. [Build and check the libraries](papers/book/library.md#build-and-check-the-libraries) · [Reviewer clients](clients/README.md)

## Project record

The research plan traces the question back to Dido’s circle and Day’s approximation to the logarithm. The audit records what each observer received and which conclusions those observations support. [Research plan](LANDFALL-LEAN-PLAN.md) · [Audit handoff](AUDIT-HANDOFF.md) · [Open questions](OPEN-QUESTIONS.md) · [Publishing and build guide](papers/README.md)

In the editorial trials, eighteen model readers each received an anonymized packet drawn from the first five papers. Four readers reported counting a slip as strictly below itself. That prompted an instruction to point to the tied slip before counting. [Trial methods and results](papers/coordination/five-paper-trials/README.md) · [Revisions and follow-up readings](papers/coordination/five-paper-trials/repairs/README.md)
