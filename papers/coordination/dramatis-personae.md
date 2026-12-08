# Shared dramatis personae

A working cast for agreement across five papers. Each quotation comes from the local introduction. The passage beneath it follows that person into the particular game and gives the evidence for what they may see, keep or decide. The earlier *Landfall* is their antecedent. [Earlier manuscript](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/landfall/LANDFALL.md)

## Alice

### There and Back Again

> **Alice**, a maker of scales. She sets the numbers in order around the rim and tries to keep pace with Eve, one equal arc for each multiplication.

**Alice** fixes one rooted nondecreasing ruler for the recognition test. On her keyboard she reports whole semitones while Eve walks in pure fifths. At the arithmetic handoff she sees a positive-digit head of public sum $S$ and writes a fixed-width record before Dido names a continuation and a bit. In Appendix C she can extend a schedule with arbitrarily long strings of silences. [Keyboard calculation in §6.4](../there-and-back-again/THERE-AND-BACK-AGAIN.md#64-two-observers-disagree-correctly) · [Lean recognition criterion](../../formal/Arithmetic/Recognition/DenseStarts.lean#L339) · [Exact handoff width](../../formal/Arithmetic/Continuation/FixedWidth.lean#L7) · [Schedule game](../there-and-back-again/THERE-AND-BACK-AGAIN.md#appendix-c) · [Local cast](../there-and-back-again/THERE-AND-BACK-AGAIN.md#dramatis-personae)

### What a Return Remembers

> **Alice**, the maker of the marked rim. She keeps one scale throughout a play. In the continued-fraction game she sees the whole head and writes a record before giving up the digits.

**Alice** can bend an installed ruler above $3/2$ while preserving the readings at halving endpoints. As a sender she sees a completed head of known digit sum. Her fixed-width record must answer Dido's later bit query after the head has been taken away. Supplying the exact scaled stopped integer changes how many more bits she must send. [Lean endpoint example](../../formal/Arithmetic/ConsecutiveCopies.lean#L175) · [Rocq public-frame cost](../../clients/return/ContinuationInspection.v#L4) · [Lean cost with the stopped integer](../../formal/Arithmetic/Continuation/CompleteRecord.lean#L113) · [Local cast](../return-remembers/WHAT-A-RETURN-REMEMBERS.md#dramatis-personae)

### Which Number Should Dido Send?

> **Alice**, the maker of that trial's fixed ruler. Her silent middle mark enters both payments.

**Alice** installs one rooted nondecreasing ruler for the payment trial. The logarithm and a strictly increasing bend issue the same calibration, H and endpoint readings. The bend moves the silent middle mark, making one payment short by exactly the other's excess. [Lean two-ruler record](../../formal/Arithmetic/SilentPassage.lean#L96) · [Endpoint judge](../../clients/optimal-recovery/DidosNumber.lean#L83) · [Local cast](../optimal-recovery/WHICH-NUMBER-SHOULD-DIDO-SEND.md#dramatis-personae)

### Rounded-lap paper (untitled)

> **Alice**, the reader of the native grid. At a native notch she counts the notches strictly below it. On the sixteenths grid she divides that count by sixteen.

**Alice** reads the fixed native grid. At $5/4$ there are four of its sixteen notches strictly below the label. Her reading is $1/4$. Hand the same label to Dido and only two of the seven departures count. [Worked comparison](../footprints/footprints.md#keep-the-slips-let-eve-walk-exactly) · [Lean two readings](../../clients/footprints/SevenSlips.lean#L57) · [Rocq two readings](../../clients/footprints/SevenSlips.v#L32) · [Local cast](../footprints/footprints.md#dramatis-personae)

### What Must Be Put Right

> **Alice** performs the divisions and hands over the stopped value. She knows where she put the dividers.

**Alice** sees the completed divisions. The final divider can change the direction of continuation while preserving the stop. She could tell Dido the direction by retaining division parity. [Terminal pair in Lean](../../clients/what-must-be-put-right/RepairOrders.lean#L49) · [Parity reader](../../formal/Arithmetic/Continuation/CompleteRecord.lean#L88) · [Local cast](../what-must-be-put-right/WHAT-MUST-BE-PUT-RIGHT.md#dramatis-personae)

## Eve

### There and Back Again

> **Eve**, a walker. She starts at 1 and multiplies by the same number between 1 and 2 at every step. Whenever the product reaches or passes 2, she halves it.

**Eve** supplies the wrap bit at each multiplication. On the three-halves walk she can call the return about to begin by toggling at witnessed halvings. In the schedule game she answers Alice by appending a run of calls one longer on each turn. Arbitrarily long runs reach every open arc at irrational stride. [Lean turn count](../../formal/Arithmetic/CarryClock.lean#L79) · [Alternate calls with settled payments](../../formal/Arithmetic/DenseReturns.lean#L63) · [Long-run criterion](../../formal/Arithmetic/CheckSchedules.lean#L40) · [Local cast](../there-and-back-again/THERE-AND-BACK-AGAIN.md#dramatis-personae)

### What a Return Remembers

> **Eve**, the walker heard at halvings. A G or an H tells how many multiplications she took to return. When she calls alternate returns, she flips her toggle at the opening.

**Eve** generates the G/H word by exact multiplication and halving. One report advances the normalized opening phase by the negative Gauss tail modulo one. When a toggle selects a return at its opening, the controller still needs each actual arrival to arm the next peg. [Lean return on the rooted walk](../../clients/return/OpeningStride.lean#L76) · [Rocq phase calculation given the tick count](../../clients/return/OpeningStride.v#L16) · [Lean alternate-return hypotheses](../../clients/return/CalledMoves.lean#L18) · [Local cast](../return-remembers/WHAT-A-RETURN-REMEMBERS.md#dramatis-personae)

### Which Number Should Dido Send?

> **Eve**, the walker. Her multiplier is secret on the carry tape and public in the two-move trial.

**Eve** supplies twelve carries from one fixed multiplier. In the estimate proof a generating rate witnesses that the tape is possible. Dido's input is the tape. When the paper discloses $m=3/2$ for the payment trial, Eve's move into the silent arrival still produces no public ruler reading. [Lean tape and bounds](../../formal/Arithmetic/CellMidpoint.lean#L811) · [Known-multiplier return](../../formal/Arithmetic/ConsecutiveCopies.lean#L167) · [Local cast](../optimal-recovery/WHICH-NUMBER-SHOULD-DIDO-SEND.md#dramatis-personae)

### Rounded-lap paper (untitled)

> **Eve**, the walker. She steps from the stored landing on the rounded lap. On the exact walk she keeps even a landing between notches and applies the same halving rule.

**Eve** starts the fourth move at $27/16$ on both walks. The shared rational move wraps to $81/64$, whose stored sixteenths key is 20. The Rocq client checks these landings and the two credited payments with the same departure and slips. [Shared Rocq move](../../rocq/Rooted.v#L8) · [Rocq fourth move](../../clients/footprints/SevenSlips.v#L42) · [Local cast](../footprints/footprints.md#dramatis-personae)

### What Must Be Put Right

> **Eve** is offstage. A clerk appends the announced digit to Alice's actual history and tells Dido when the old entry was reused.

**Eve** is offstage in this experiment. The clerk applies the same public continuation to the actual history. The reuse notice is truthful on both histories. The history column is available to the verifier. [Ledger and notice](../what-must-be-put-right/WHAT-MUST-BE-PUT-RIGHT.md#two-boxes-in-didos-ledger) · [Rocq evaluator](../../clients/what-must-be-put-right/RepairOrders.v#L23) · [Local cast](../what-must-be-put-right/WHAT-MUST-BE-PUT-RIGHT.md#dramatis-personae)

## Dido

### There and Back Again

> **Dido**, a queen with a length of string. She keeps the measure of Alice's first advance. As referee she judges from the marks and reports she receives whether Alice has paid that length again.

**Dido** has a fixed length of string. The circle encloses the greatest area. As referee she saves the first advance. Two endpoint marks and the wrap give a total. A controller rearmed at each arrival sends one bit about its constituent moves. In §6.5 she hears a different payment when Eve replays a rounded fifth exactly. At the head handoff she names a late query. At two bookmarked halvings she can pass a bound to the next listener. On the replay board she reads a counter only at the finish. [Geometric source in §1.1](../there-and-back-again/THERE-AND-BACK-AGAIN.md#11-dido-buys-an-island) · [Lean settlement](../../formal/Arithmetic/MovePassage.lean#L154) · [Seven payments](../there-and-back-again/THERE-AND-BACK-AGAIN.md#fourth-fifth) · [Handoff in §8.3](../there-and-back-again/THERE-AND-BACK-AGAIN.md#83-find-the-exact-cost-of-the-handoff) · [Worked bookmark handoff](../../formal/Arithmetic/BookmarkTrace.lean#L66) · [Board replay in Rocq](../../clients/ReplayCounter.v#L33) · [Local cast](../there-and-back-again/THERE-AND-BACK-AGAIN.md#dramatis-personae)

### What a Return Remembers

> **Dido**, a listener who can name two halvings and keep listening to compare their errors. At the handoff she chooses a continuation and a bit to ask for after Alice has written. On a called return she gets the endpoint marks and one bit saying whether every move reached its peg.

**Dido** chooses stop or append and a bit index at the head handoff. In the settlement game she compares the endpoint total with the saved piece times the number of moves and receives an all-reached bit. In the bookmark game she gets two occurrence names and the tags from her witnessed opening. When she marks the opening and the third closing, either can win on GHH. With GHHGHHH the opening wins while the scheduled receiver still waits. [Late query in §3](../return-remembers/WHAT-A-RETURN-REMEMBERS.md#3-stop-before-hearing-the-question) · [Lean payment on a settled return](../../clients/return/CalledMoves.lean#L9) · [Lean seven-report comparison](../../clients/return/TagAgreement.lean#L45) · [Rocq soundness of a definite verdict](../../clients/return/TagAgreement.v#L6) · [Local cast](../return-remembers/WHAT-A-RETURN-REMEMBERS.md#dramatis-personae)

### Which Number Should Dido Send?

> **Dido**, the sender of the fraction. She hears twelve carries. Later she signs for a total and can use a controller's bit to judge its two payments.

**Dido** sends $71/120$ for least worst-case rate error, or $10/17$ to survive either next informative carry under the closed residual test. The midpoint's recipient recovers the edges. With the clock covered, the same next zero can require different updates. Later Dido signs for each of two moves when the total is exact and the controller's bit is true. The controller privately held each actual arrival. [Lean estimate](../../clients/optimal-recovery/DidosNumber.lean#L9) · [Survival test](../../formal/Arithmetic/CellMidpoint.lean#L301) · [Clock collision](../../clients/optimal-recovery/DidosNumber.lean#L57) · [Two checked moves](../../clients/optimal-recovery/DidosNumber.lean#L97) · [Local cast](../optimal-recovery/WHICH-NUMBER-SHOULD-DIDO-SEND.md#dramatis-personae)

### Rounded-lap paper (untitled)

> **Dido**, the collector of departure slips. With the complete row and a named start she can retrace the journey. She reads a label by counting the slips strictly below it and dividing by the number of slips.

**Dido** receives distinct departure slips from a complete lap. The verifier establishes completeness. Given a starting slip she finds each successor by rank and wrap count. At $5/4$ she counts two of seven, giving $2/7$. Replaying the fourth move exactly on this ruler changes its payment from $4/7$ to $5/7$. Lean proves the lifted rotation for any complete lap. Rocq checks the seven-key example and the missing-slip control. Uniform convergence over finer grids is proved in the manuscript. [Lean rank theorem](../../formal/Arithmetic/NativeRank.lean#L27) · [Rocq finite decoder](../../clients/footprints/SevenSlips.v#L22) · [Limit argument](../footprints/footprints.md#put-a-mark-where-eve-has-never-stood) · [Local cast](../footprints/footprints.md#dramatis-personae)

### What Must Be Put Right

> **Dido** keeps the ledger. She gets the slip, a notice and an order naming the box she may correct.

**Dido** may write in the box named by the order. From the same stopped slip she can correct the magnitude to $1/8$. The two possible continued values require different entries. Both kernels check the criterion for a fixed record and order. [Lean writer](../../clients/what-must-be-put-right/RepairOrders.lean#L13) · [Two orders in Rocq](../../clients/what-must-be-put-right/RepairOrders.v#L32) · [Local cast](../what-must-be-put-right/WHAT-MUST-BE-PUT-RIGHT.md#dramatis-personae)
