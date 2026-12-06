import LeanVerify.Correctness
namespace LeanVerify
def synckit_kitInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (synckit_kitMint synckit_kitInit 2 (2 * synckit_kitUnitCostWei)).isSome = true := by decide
example : synckit_kitMint { synckit_kitInit with locked := 2 } 1 synckit_kitUnitCostWei = none := by decide
example : synckit_kitAcceptOwner synckit_kitInit 0 = none := by decide
end LeanVerify
