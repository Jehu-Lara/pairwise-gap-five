import Lower
open Lower Lean Grind
set_option maxRecDepth 20000
namespace L6
/-- block sizes [3, 2, 1], marginals ['99/311', '95/311', '117/311'] -/
def C : Cert := { n := 6, Ts := [41, 49, 42, 50, 44, 52], p := [(7,99),(24,95),(32,117)], U := 311, K := 6, dd := 4, c0p := 2, c0n := 0 , qp := [(0,0,6),(1,1,6),(2,2,6),(3,3,10),(4,4,10),(5,5,22),(0,1,2),(0,2,2),(1,2,2),(3,4,2)] , qn := [(0,3,2),(0,4,2),(1,3,2),(1,4,2),(2,3,2),(2,4,2),(0,5,6),(1,5,6),(2,5,6),(3,5,8),(4,5,8)], a := 311, b := 230 }
theorem hc : chk C = true := by decide +kernel
theorem h0 : rows C 0 64 = true := by decide +kernel
theorem all (s : Nat) (h : s < 2^C.n) : row C s = true := by
  have h : s < 64 := h
  by_cases k0 : s < 64
  · exact rows_ok C 0 64 h0 s (by omega) (by omega)
  omega
variable (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
/-- the gap for 6 elements is at least 311/230 -/
theorem cota : GapAtLeast R 6 311 230 := gap C hc all
#print axioms cota
end L6
