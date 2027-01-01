import PrefixOrders

open OrderMenus
namespace Control

def family : Finset (Finset ℕ) :=
  {{0,1,2,3,6}, {0,1,2,4,6}, {0,1,2,5,6},
   {0,3,4,5,6}, {1,3,4,5,6}, {2,3,4,5,6}}

def orderA : List ℕ := [6,0,1,2,3,4,5]
def orderB : List ℕ := [6,3,4,5,0,1,2]

def actual : Layout ℕ := fun s =>
  (if 0 ∈ s ∧ 1 ∈ s then orderA else orderB).filter (· ∈ s)

theorem shared : cost family actual = 13 := by decide
theorem direct : RatioClaim := acceptedRatios
theorem original : Claim := accepted
theorem capped : CappedClaim := acceptedCapped
theorem threshold : SharpClaim := acceptedSharp
#print axioms shared
#print axioms direct
end Control
