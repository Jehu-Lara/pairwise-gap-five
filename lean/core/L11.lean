import Lower
open Lower Lean Grind
set_option maxRecDepth 20000
namespace L11
/-- block sizes [5, 5, 1], marginals ['5/16', '7/20', '27/80'] -/
def C : Cert := { n := 11, Ts := [1057, 1089, 1153, 1281, 1537, 1058, 1090, 1154, 1282, 1538, 1060, 1092, 1156, 1284, 1540, 1064, 1096, 1160, 1288, 1544, 1072, 1104, 1168, 1296, 1552], p := [(31,25),(992,28),(1024,27)], U := 80, K := 25, dd := 4, c0p := 12, c0n := 0 , qp := [(0,0,14),(1,1,14),(2,2,14),(3,3,14),(4,4,14),(5,5,14),(6,6,14),(7,7,14),(8,8,14),(9,9,14),(10,10,88),(0,1,2),(0,2,2),(0,3,2),(0,4,2),(1,2,2),(1,3,2),(1,4,2),(2,3,2),(2,4,2),(3,4,2),(5,6,2),(5,7,2),(5,8,2),(5,9,2),(6,7,2),(6,8,2),(6,9,2),(7,8,2),(7,9,2),(8,9,2)] , qn := [(0,5,2),(0,6,2),(0,7,2),(0,8,2),(0,9,2),(1,5,2),(1,6,2),(1,7,2),(1,8,2),(1,9,2),(2,5,2),(2,6,2),(2,7,2),(2,8,2),(2,9,2),(3,5,2),(3,6,2),(3,7,2),(3,8,2),(3,9,2),(4,5,2),(4,6,2),(4,7,2),(4,8,2),(4,9,2),(0,10,12),(1,10,12),(2,10,12),(3,10,12),(4,10,12),(5,10,14),(6,10,14),(7,10,14),(8,10,14),(9,10,14)], a := 8000, b := 5793 }
theorem hc : chk C = true := by decide +kernel
theorem h0 : rows C 0 128 = true := by decide +kernel
theorem h1 : rows C 128 128 = true := by decide +kernel
theorem h2 : rows C 256 128 = true := by decide +kernel
theorem h3 : rows C 384 128 = true := by decide +kernel
theorem h4 : rows C 512 128 = true := by decide +kernel
theorem h5 : rows C 640 128 = true := by decide +kernel
theorem h6 : rows C 768 128 = true := by decide +kernel
theorem h7 : rows C 896 128 = true := by decide +kernel
theorem h8 : rows C 1024 128 = true := by decide +kernel
theorem h9 : rows C 1152 128 = true := by decide +kernel
theorem h10 : rows C 1280 128 = true := by decide +kernel
theorem h11 : rows C 1408 128 = true := by decide +kernel
theorem h12 : rows C 1536 128 = true := by decide +kernel
theorem h13 : rows C 1664 128 = true := by decide +kernel
theorem h14 : rows C 1792 128 = true := by decide +kernel
theorem h15 : rows C 1920 128 = true := by decide +kernel
theorem all (s : Nat) (h : s < 2^C.n) : row C s = true := by
  have h : s < 2048 := h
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
  by_cases k8 : s < 1152
  · exact rows_ok C 1024 128 h8 s (by omega) (by omega)
  by_cases k9 : s < 1280
  · exact rows_ok C 1152 128 h9 s (by omega) (by omega)
  by_cases k10 : s < 1408
  · exact rows_ok C 1280 128 h10 s (by omega) (by omega)
  by_cases k11 : s < 1536
  · exact rows_ok C 1408 128 h11 s (by omega) (by omega)
  by_cases k12 : s < 1664
  · exact rows_ok C 1536 128 h12 s (by omega) (by omega)
  by_cases k13 : s < 1792
  · exact rows_ok C 1664 128 h13 s (by omega) (by omega)
  by_cases k14 : s < 1920
  · exact rows_ok C 1792 128 h14 s (by omega) (by omega)
  by_cases k15 : s < 2048
  · exact rows_ok C 1920 128 h15 s (by omega) (by omega)
  omega
variable (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
/-- the gap for 11 elements is at least 8000/5793 -/
theorem cota : GapAtLeast R 11 8000 5793 := gap C hc all
#print axioms cota
end L11
