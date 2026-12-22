import UltimateL_CapturedMeet

/-!
# Induced genericity in the upstream forcing sense (Lemma 2.15)

This is a relative theorem, not a construction of the side forcing.
Its source structure must support the stated ZFC reasoning and its
target must have externally accessible ω. Self-genericity is the
conclusion required from Corollary 2.9. No directedness, compatibility,
density-meeting property or lift of arbitrary finite graphs is assumed.
-/

namespace UltimateL.CollapseTrace

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.CaptureModel
open UltimateL.GenericCriterion

universe u v
variable {M : Structure.{u}} {N : Structure.{v}} {j : M.Domain → N.Domain}
  (e : Pe_d (M := M) (N := N) j) (z : M.Models ZFC) (n : N.Models KP)

local notation "Z" => ZFC.models_zf_l z
local notation "m" => ZF.modelsKP (ZFC.models_zf_l z)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))

/-- Order on the source carrier, with YesMetaZFC's carrier-as-zero convention. -/
def OrderGraph (M : Structure.{u}) (P R : M.Domain) : Prop :=
  ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b

include e n in
theorem induced_upward (km : M.Models KP) {P a b : M.Domain}
    (ha : Induced M N j P a) (bp : M.mem b P) (ab : Ft_le_d (M := M) a b) :
    Induced M N j P b := by
  have good := (induced_iff_good e km n ⟨a, ha.1⟩).mp ha
  exact (induced_iff_good e km n ⟨b, bp⟩).mpr
    ((localTower e n P).good_upward (c := ⟨a, ha.1⟩) (a := ⟨b, bp⟩) good ab)

include e n in
/-- Both carriers, with directedness witnessed by an internal meet. -/
theorem induced_filter {ω δ V P : M.Domain}
    (hw : M.IsOmega ω) (std : Acc N.mem (j ω))
    (limit : M.IsLimitOrdinal δ) (rank : V_d I δ V)
    (carrier : Ft_carrier_d I ω V P ∨ Ct_carrier_d I ω V P)
    (ne : ∃ p, Induced M N j P p) :
    (localTower e n P).IsFilter (ran (M := M) (N := N) j) := by
  have characterization := @induced_iff_good M N j e m n P
  refine ⟨?_, fun ha h => (localTower e n P).good_upward ha h, ?_⟩
  · obtain ⟨p, hp⟩ := ne
    exact ⟨⟨p, hp.1⟩, (characterization _).mp hp⟩
  · intro a b ha hb
    obtain ⟨c, hc, ca, cb⟩ := induced_directed e n Z hw std limit rank carrier
      ((characterization a).mpr ha) ((characterization b).mpr hb)
    exact ⟨⟨c, hc.1⟩, (characterization _).mp hc, ca, cb⟩

include e n in
/-- Conditional form of Lemma 2.15 with the exact upstream `Generic_d`.
The nonempty witness may be any captured parameter, e.g. the original p. -/
theorem induced_generic {ω δ V P R : M.Domain}
    (hw : M.IsOmega ω) (std : Acc N.mem (j ω))
    (limit : M.IsLimitOrdinal δ) (rank : V_d I δ V)
    (carrier : Ft_carrier_d I ω V P ∨ Ct_carrier_d I ω V P)
    (order : OrderGraph M P R)
    {W : N.Domain → Prop}
    (supportLow : ∀ a, M.mem a P → ∀ x, towerSupport N (j a) x → W x)
    (antichainLow : ∀ A, Maximal M P R P A → W (j A))
    (sg : Capture.selfGeneric (towerSupport N) (towerMember N) (members N)
      (Maximal N (j P) (j R) (j P)) (Capture.trace (ran (M := M) (N := N) j) W))
    (ne : ∃ p, Induced M N j P p) :
    Generic_d M P R P (Induced M N j P) := by
  have O : Cond_order_d M P R P :=
    carrier.elim (fun f => ft_order_l Z f order) (fun q => ct_order_l Z q order)
  refine generic_of_maximal z O ?_ ne ?_ ?_ (meets_maximal e m n.1 supportLow antichainLow sg)
  · intro p hp
    exact ⟨hp.1, fun h => KP.mem_irrefl_d m P (h ▸ hp.1)⟩
  · intro p q hp hq hpq
    exact induced_upward e n m hp hq ((order p q).mp hpq).2.2
  · intro a b ha hb
    obtain ⟨c, hc, ca, cb⟩ := induced_directed e n Z hw std limit rank carrier ha hb
    exact ⟨c, hc, (order c a).mpr ⟨hc.1, ha.1, ca⟩, (order c b).mpr ⟨hc.1, hb.1, cb⟩⟩

include e n in
/-- Combined use of Lemma 2.15 and Remark 2.16. -/
theorem induced_generic_with_parameter {ω δ V P R p : M.Domain}
    (hw : M.IsOmega ω) (std : Acc N.mem (j ω))
    (limit : M.IsLimitOrdinal δ) (rank : V_d I δ V)
    (carrier : Ft_carrier_d I ω V P ∨ Ct_carrier_d I ω V P)
    (order : OrderGraph M P R)
    {W : N.Domain → Prop}
    (supportLow : ∀ a, M.mem a P → ∀ x, towerSupport N (j a) x → W x)
    (antichainLow : ∀ A, Maximal M P R P A → W (j A))
    (sg : Capture.selfGeneric (towerSupport N) (towerMember N) (members N)
      (Maximal N (j P) (j R) (j P)) (Capture.trace (ran (M := M) (N := N) j) W))
    (hp : M.mem p P)
    (captured : towerMember N (j p)
      (Capture.trace (Capture.trace (ran (M := M) (N := N) j) W) (towerSupport N (j p)))) :
    Generic_d M P R P (Induced M N j P) ∧ Induced M N j P p := by
  have gp := (induced_iff_capture e m hp (supportLow p hp)).mpr captured
  exact ⟨induced_generic e z n hw std limit rank carrier order supportLow antichainLow sg
    ⟨p, gp⟩, gp⟩

end UltimateL.CollapseTrace
