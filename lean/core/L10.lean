import Lower
open Lower Lean Grind
set_option maxRecDepth 20000
namespace L10
/-- block sizes [5, 4, 1], marginals ['631/1998', '617/1998', '125/333'] -/
def C : Cert := { n := 10, Ts := [545, 577, 641, 769, 546, 578, 642, 770, 548, 580, 644, 772, 552, 584, 648, 776, 560, 592, 656, 784], p := [(31,631),(480,617),(512,750)], U := 1998, K := 20, dd := 4, c0p := 6, c0n := 0 , qp := [(0,0,12),(1,1,12),(2,2,12),(3,3,12),(4,4,12),(5,5,16),(6,6,16),(7,7,16),(8,8,16),(9,9,74),(0,1,2),(0,2,2),(0,3,2),(0,4,2),(1,2,2),(1,3,2),(1,4,2),(2,3,2),(2,4,2),(3,4,2),(5,6,2),(5,7,2),(5,8,2),(6,7,2),(6,8,2),(7,8,2)] , qn := [(0,5,2),(0,6,2),(0,7,2),(0,8,2),(1,5,2),(1,6,2),(1,7,2),(1,8,2),(2,5,2),(2,6,2),(2,7,2),(2,8,2),(3,5,2),(3,6,2),(3,7,2),(3,8,2),(4,5,2),(4,6,2),(4,7,2),(4,8,2),(0,9,12),(1,9,12),(2,9,12),(3,9,12),(4,9,12),(5,9,14),(6,9,14),(7,9,14),(8,9,14)], a := 39960, b := 29033 }
theorem hc : chk C = true := by decide +kernel
theorem h0 : rows C 0 128 = true := by decide +kernel
theorem h1 : rows C 128 128 = true := by decide +kernel
theorem h2 : rows C 256 128 = true := by decide +kernel
theorem h3 : rows C 384 128 = true := by decide +kernel
theorem h4 : rows C 512 128 = true := by decide +kernel
theorem h5 : rows C 640 128 = true := by decide +kernel
theorem h6 : rows C 768 128 = true := by decide +kernel
theorem h7 : rows C 896 128 = true := by decide +kernel
theorem all (s : Nat) (h : s < 2^C.n) : row C s = true := by
  have h : s < 1024 := h
  by_cases k0 : s < 128
  · exact rows_ok C 0 128 h0 s (by omega) (by omega)
  by_cases k1 : s < 256
  · exact rows_ok C 128 128 h1 s (by omega) (by omega)
  by_cases k2 : s < 384
  · exact rows_ok C 256 128 h2 s (by omega) (by omega)
  by_cases k3 : s < 512
  · exact rows_ok C 384 128 h3 s (by omega) (by omega)
  by_cases k4 : s < 640
  · exact rows_ok C 512 128 h4 s (by omega) (by omega)
  by_cases k5 : s < 768
  · exact rows_ok C 640 128 h5 s (by omega) (by omega)
  by_cases k6 : s < 896
  · exact rows_ok C 768 128 h6 s (by omega) (by omega)
  by_cases k7 : s < 1024
  · exact rows_ok C 896 128 h7 s (by omega) (by omega)
  omega
variable (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
/-- the gap for 10 elements is at least 39960/29033 -/
theorem cota : GapAtLeast R 10 39960 29033 := gap C hc all
#print axioms cota
end L10
