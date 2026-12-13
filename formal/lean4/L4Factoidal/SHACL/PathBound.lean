/-
A recursion bound for SHACL property paths. The data graph alone does not
bound the length of a path in the shapes graph. Each syntax step uses fuel,
including the sequence tail. For each transitive closure allow room for
all subjects, objects and the focus node, plus a final saturation check.
PathTheorems proves this sufficient for every decoded path.
-/
import L4Factoidal.SHACL.PathSyntax

namespace L4Factoidal.SHACL

mutual
  def Path.fuel (n : Nat) : Path → Nat
    | .pred _ | .inverse (.pred _) => 1
    | .inverse p | .zeroOrOne p => p.fuel n + 1
    | .seq ps | .alt ps => Path.listFuel n ps + 1
    | .oneOrMore p | .zeroOrMore p => p.fuel n + 2 * n + 3

  def Path.listFuel (n : Nat) : List Path → Nat
    | [] => 1
    | p :: ps => p.fuel n + Path.listFuel n ps + 1
end

end L4Factoidal.SHACL
