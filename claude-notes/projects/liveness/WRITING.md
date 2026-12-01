# Writing guide for this project's notes, reports and answers

Written 2026-10-28 at the owner's request, after a liveness argument came back as "not readable for
human readers".  Sources read for it: Wikipedia's "Signs of AI writing" (the catalogue of habits that
make machine prose tiresome; most of its examples are quoted from that page) and Orwell's "Politics and
the English Language" (the six rules).  The sentence-level advice also follows what every good manual
says (Williams, *Style*; Gopen and Swan, "The Science of Scientific Writing"; the US plain-language
guidelines): put the actor in the subject and the action in the verb, old information before new, the
important word at the end.

The guide applies to everything written for a person: plan documents, hand-offs, design notes, review
reports, commit messages, and answers in the chat.  Lean comments and docstrings follow the same rules
at smaller scale.

## 1. Before writing

**Know who reads it and what they will do with it.**  A hand-off is read by someone who must act in a
fresh session; a decision record by the owner deciding; a sketch by someone judging whether an argument
works.  Write for that reader's next action, not for completeness.

**Decide the one thing the text must leave in the reader's head.**  If you cannot say it in one
sentence, you do not yet know what you are writing.  That sentence goes first.

## 2. Structure

1. **Lead with the answer.**  The first paragraph states the result, the decision, or the verdict.
   Context, method and caveats come after.  Never open with what you are about to do.
2. **One idea per paragraph, in a sentence a reader can carry.**  A paragraph that needs a colon-list
   inside it is two paragraphs.
3. **Prose by default; a list only for parallel items** (steps, options, files).  A list item is one or
   two sentences, never a paragraph.  Do not start items with a bold label and a colon ("**Scope:** …"):
   that is an outline pretending to be prose.  If the labels matter, make them a table's first column
   or write sentences.
4. **Headings say something.**  "Why the drop is closer to hardware", not "Analysis".  Sentence case,
   not Title Case.  No heading without a body under it.  Under about 500 words, no headings at all.
5. **A table is for data a reader compares across rows.**  Not for two facts, and not as a substitute
   for an explanation.  A one-row table is a sentence.
6. **End when the content ends.**  No "In summary", no restating the lead, no offer of further help.

## 3. Sentences

1. **Short.**  About twenty words.  One clause does one job.  Two ideas joined by a semicolon or a
   dash are two sentences.
2. **The actor is the subject, the action is the verb.**  "The PLIC latches the source", not "latching
   of the source is performed by the PLIC".  Active voice unless the actor is unknown or irrelevant.
3. **Subject and verb close together.**  A parenthesis or a clause between them makes the reader hold
   the subject in memory.  Move the aside to its own sentence.
4. **Old information first, new information last.**  Start the sentence with what the reader already
   knows; put the point at the end, where stress falls.
5. **Say "is" when you mean is.**  "The reservation is MachCSL's device", not "serves as", "stands
   as", "features", "boasts".
6. **No stacked qualifiers in parentheses.**  A citation in parentheses is fine; a second idea is not.
   A sentence with two parentheses is three sentences.
7. **No trailing participle that adds vague significance** ("…, highlighting its importance").  If the
   consequence matters, state it as a sentence.

## 4. Words

1. **Plain words.**  Use, not utilise; show, not demonstrate (unless a demonstration happened); before,
   not prior to; because, not due to the fact that.  A short word that says it beats a long one.
2. **No stock phrases.**  "Rich tapestry", "pivotal", "landscape", "delve", "nuanced", "robust",
   "seamless", "leverage", "underscore", "testament to", "crucial" are warning signs; so is any
   phrase you have seen a hundred times.
3. **No negative parallelism.**  "Not X but Y", "not only X but also Y", "Y rather than X" as a way of
   saying Y.  Say Y.  Argue against X only if the reader actually believes X.
4. **No rule of three for its own sake.**  Three adjectives or three examples because three sounds
   complete.  Give the number the matter has.
5. **One name per thing.**  Pick a term and keep it.  Do not cycle synonyms to avoid repetition
   ("the reservation … the window … the exclusion token").  Repetition of the right word is clarity.
6. **No inflation.**  Nothing "marks a milestone", is "fundamental", or "lays the groundwork".
   State what changed.  Mark opinions with "Judgment:" and leave the rest as fact.
7. **No hedging about what is not known** unless the gap is the point, and then say what was looked
   for and where.  "Not widely documented" is a sign of not having looked.
8. **Define a term before using it**, in the sentence where it first appears or just before.  A reader
   of a plan should not need the glossary of a previous document.
9. **Name a Lean identifier only when the reader must look it up**, and then give its file.  Otherwise
   say what it is in words.  Code, commands and error text go in code blocks, not in prose.
10. **Numbers belong in a table or on their own line**, and only if they change what the reader does.

## 5. Formatting

- No emoji.  No title case.  Bold at most for the first words of a list item or a paragraph that
  must be found by scanning; never a whole sentence; never several bolds per sentence.
- Straight quotes.  No em-dash asides; use a comma, a colon, or a new sentence.  (Spaced em dashes
  around asides are the single most recognisable machine habit.)
- One heading level at a time; no skipping.  No "Conclusion" or "Summary" sections.
- Markdown lists for parallel items only; otherwise paragraphs.

## 6. Technical arguments in particular

1. **State the claim, then the argument, then the evidence.**  A reader should be able to stop after
   the claim and know what you believe; after the argument and know why; after the evidence and be
   able to check.
2. **Each step of a proof sketch is a sentence a mathematician would say aloud**: what holds, why,
   what it needs.  Notation inside the sentence only if it is shorter than the words and already
   defined.  "The spinner's loads must eventually see the release store, which the visibility
   assumption guarantees" — not "SF1 with A := Fresh i t a; assumption (V)".
3. **Tag the assumptions a step uses in words**, at the end of the step: "This uses the tick
   assumption."  A legend of letters forces the reader to translate.
4. **Put the file:line references where a checker needs them**, usually in a parenthesis at the end of
   the sentence or in a footnote-like last paragraph, not in the middle of the argument.
5. **Separate what is proved, what is assumed, and what is judged**, by saying which each is.

## 7. Before sending: a checklist

- Does the first sentence state the result?
- Would the reader lose anything if every parenthesis were deleted?  Delete those they would not miss.
- Is any sentence over thirty words?  Split it.
- Is there a bold-label bullet list?  Turn it into sentences or a table.
- Is there a "not X but Y", a trio, a trailing "highlighting…", a "serves as"?  Fix each.
- Is every term defined before use?  Is every identifier necessary?
- Is there an opening about what you are going to do, or a closing summary?  Cut it.
- Read it aloud once.  Anything you would not say, rewrite.

## 8. An example

Before (from the first draft of `liveness/liveness-sketch.md`):

> **3.2 The PLIC latches source 10.**  The PLIC root must take its gateway arm with source 10 while the
> level is high.  *Rule* SF1 with `A := Arm plic Plic.body 2 0` (the gateway) then `Arm plic plicSrcNode nsrc
> 10`: enabled whenever the root is at the node, which it is infinitely often because its body is total and
> returns to its head (Lemma H′ for device roots: `WF (Prog i)`, (S″), and the arms' totality (E10));
> *assumption* (D).  `latch` sets `pending 10`.

After:

> The PLIC notices the UART.  The PLIC's program loops forever: at the top of each pass it chooses
> between its two arms, and the gateway arm chooses which source to sample.  Because every arm answers,
> the loop always comes back to the top; the device-progress assumption says it keeps running, so it
> reaches the top infinitely often.  The device-arm assumption then says that, infinitely often, the
> gateway arm samples source 10.  The UART's interrupt level stays high until the FIFO is drained, so one
> of those samples finds it high and latches source 10 as pending.
