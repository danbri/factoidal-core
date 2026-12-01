# Binding external frame replies to the active navigation

The Lean DOM now has an opt-in external request stamp at each queue producer.
Insertion, src assignment, targeted form submission and targeted links each
give a new generation even when the destination string repeats. The existing
host queue remains available without the opt-in. Tracked pending requests are
limited to 64 frames.

The first bridge reads the live DOM frame and the active top document's network
state for a direct child iframe. It captures the container origin, sandbox,
CSP and referrer policy, then calls the Lean frame admission reducer. Each
wire carries the document session, frame node, generation and DOM arena stamp,
as well as the transfer and hop. The host is expected to return that ticket
with the wire's result. Rechecking the live owner at the reply and again at
attachment prevents an obsolete accepted document from being used. The
arena stamp also revokes a load after an unrelated recorded DOM mutation.
This is conservative while the bridge is disabled.

Three Lean theorems cover stale owner rejection, stale hop rejection and
refusing attachment of a revoked result. The guards use actual Lean DOM
insertion/removal/reinsertion, repeated same-URL generations, wrong session
and node, DNS hop replay, no-referrer, CSP/XFO denial and sandboxed origin.
The admission policy's separate guards still cover the full ancestor chain
and child policy processing.

No host dispatch or remote attachment is enabled. The renderer still needs
to own and retire each pending ticket, cancel disappeared frames, and attach
only the approved result to the unchanged frame. Same-origin scripting needs
the child policy scoped within the page realm. Separated realms need their
own child policy and network client, and nested frames need each active
ancestor. Replace the broad mutation fence with targeted invalidation before
activating busy pages. Package replay and activation timings remain pending.
