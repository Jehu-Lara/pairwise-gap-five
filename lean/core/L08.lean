import Lower
open Lower Lean Grind
set_option maxRecDepth 20000
namespace L8
/-- block sizes [4, 3, 1], marginals ['414/1223', '393/1223', '416/1223'] -/
def C : Cert := { n := 8, Ts := [145, 161, 193, 146, 162, 194, 148, 164, 196, 152, 168, 200], p := [(15,414),(112,393),(128,416)], U := 1223, K := 12, dd := 4, c0p := 6, c0n := 0 , qp := [(0,0,8),(1,1,8),(2,2,8),(3,3,8),(4,4,12),(5,5,12),(6,6,12),(7,7,42),(0,1,2),(0,2,2),(0,3,2),(1,2,2),(1,3,2),(2,3,2),(4,5,2),(4,6,2),(5,6,2)] , qn := [(0,4,2),(0,5,2),(0,6,2),(1,4,2),(1,5,2),(1,6,2),(2,4,2),(2,5,2),(2,6,2),(3,4,2),(3,5,2),(3,6,2),(0,7,8),(1,7,8),(2,7,8),(3,7,8),(4,7,10),(5,7,10),(6,7,10)], a := 2446, b := 1789 }
theorem hc : chk C = true := by decide +kernel
theorem h0 : rows C 0 64 = true := by decide +kernel
theorem h1 : rows C 64 64 = true := by decide +kernel
theorem h2 : rows C 128 64 = true := by decide +kernel
theorem h3 : rows C 192 64 = true := by decide +kernel
theorem all (s : Nat) (h : s < 2^C.n) : row C s = true := by
  have h : s < 256 := h
  by_cases k0 : s < 64
  · exact rows_ok C 0 64 h0 s (by omega) (by omega)
  by_cases k1 : s < 128
  · exact rows_ok C 64 64 h1 s (by omega) (by omega)
  by_cases k2 : s < 192
  · exact rows_ok C 128 64 h2 s (by omega) (by omega)
  by_cases k3 : s < 256
  · exact rows_ok C 192 64 h3 s (by omega) (by omega)
  omega
variable (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
/-- the gap for 8 elements is at least 2446/1789 -/
theorem cota : GapAtLeast R 8 2446 1789 := gap C hc all
#print axioms cota
end L8
