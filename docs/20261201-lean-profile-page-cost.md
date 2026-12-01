# Profile page read and rendering cost

Opening Bookmarks or History used to ask Guest for every profile container.
The page operation also decoded all resource bodies and built both lists.
Lean now selects the single LWS container for the requested page, and
filters resource kinds before decoding their JSON. The complete profile
read keeps the original scope. The outgoing page content uses the same
existing bookmark and history renderers.

An isolated local Lean interpreter fixture contained 60 bookmarks and
1,200 visits across 120 days. Ten warm executions returned matching
output hashes for each page. Bookmarks went from 5,892 ms to 487 ms total
and History went from 6,117 ms to 5,652 ms total. These measurements cover
the Lean page operation. The package and visible desktop timings remain
pending. The Guest-side change reduces requests structurally from one
listing per profile container to one plus that container's pagination.

Lean checked the two page-to-container theorems. No Rust files changed.
