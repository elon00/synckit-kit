import LeanVerify.Invariants
namespace LeanVerify
theorem synckit_kit_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : synckit_kitMint st amt val = none := by
  simp [synckit_kitMint, hLock]

theorem synckit_kit_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * synckit_kitUnitCostWei) : synckit_kitMint st amt val = none := by
  unfold synckit_kitMint
  simp [Nat.not_le_of_lt hUnder]

theorem synckit_kit_zero_owner_rejected (st : ContractState) :
    synckit_kitAcceptOwner st 0 = none := by
  simp [synckit_kitAcceptOwner]
end LeanVerify
