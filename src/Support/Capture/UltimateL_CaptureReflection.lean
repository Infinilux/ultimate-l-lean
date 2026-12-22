import UltimateL_CaptureLift
import YesMetaZFC.SetTheory.Stationary.FullProjection
import YesMetaZFC.SetTheory.InaccessibleHierarchy

import YesMetaZFC.SetTheory.Stationary.FullCompatibility
import YesMetaZFC.SetTheory.Stationary.CountableCompatibility

/-!
# Poveda 2.8.1: reflection in the target of the embedding

The large-cardinal input itself is not postulated as an axiom.  We isolate
and prove the contradiction *in the target* given the transferred tower,
the restriction graph and the moved badness condition.  In this file κ
is the original critical point and δ denotes its image.
-/

namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Stationary
open UltimateL.Prelim
open UltimateL.Capture

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
    {k : Kind} {ω δ A B X Y J D T G L R S N b E V P c : M.Domain}
    {r : M.Domain → M.Domain → Prop}

/-- Stationarity yields an elementary substructure H with prescribed finite
parameters and H ∩ X in c. The hull and its exact trace are derived using
the upstream closure coding lemmas; no stationarity lifting is assumed. -/
theorem stationary_model (C : M.Models ZFC) (hw : M.IsOmega ω)
    (above : M.mem ω δ) (card : M.IsCardinal I δ)
    (sk : SkolemGraph I ω A D T G r) (tuples : Fseq_space_d I ω A L)
    (prod : M.IsCartesianProduct I D T L)
    (stat : Fs_stationary_d I ω X S c) (inside : Sub M X A)
    (ne : ∃ u, M.mem u X) (size : ∀ t, M.mem t c → Small I k ω δ t)
    {n : Nat} (params : Fin n → M.Domain) (ha : ∀ i, M.mem (params i) A) :
    ∃ H t, Elem M r A H ∧ Small I k ω δ H ∧ (∀ i, M.mem (params i) H) ∧
      M.mem t c ∧ Trace M H X t := by
  let Z := ZFC.models_zf_l C
  obtain ⟨u, ux⟩ := ne
  obtain ⟨B, finite, bspec⟩ := ZF.finite_params_l I Z hw (push u params)
  have bcount := ZF.finite_countable_l I Z hw finite
  have ba : M.MemberSubset B A := by
    intro x hx
    obtain ⟨i, rfl⟩ := (bspec x).mp hx
    exact push_mem (inside u ux) ha i
  have bs : Small I k ω δ B := by
    cases k with
    | full => exact strict_of_bound Z card above bcount
    | countable => exact bcount
  obtain ⟨Q, G', prod', fun', eq⟩ := ft_rules_l I C hw tuples prod sk.fn sk.count
    ba bcount inside ((bspec u).mpr ⟨0, rfl⟩) ux stat.1
  obtain ⟨F, ff, refineClosed⟩ := fc_scalar_l I Z hw stat.1 prod' fun'
  obtain ⟨t, tc, closed⟩ := stat.2.2.2 F ff
  have tx := stat.2.1 t tc
  obtain ⟨U, un⟩ := KP.exists_unionOfTwo (ZF.modelsKP Z) B t
  have ua : M.MemberSubset U A := fun x h =>
    ((un x).mp h).elim (ba x) (fun hx => inside x (tx x hx))
  have us := small_pair_union Z hw above card bs (size t tc) un
  obtain ⟨_, _, H, _, _, _, _, _, hull⟩ :=
    ZF.fc_hull_chain_l I Z hw (T := T) sk.fn ua
  have bh : Sub M B H := fun x h => hull.1 x ((un x).mpr (Or.inl h))
  have th : Sub M t H := fun x h => hull.1 x ((un x).mpr (Or.inr h))
  have seed : Fc_seed_d I ω A T G B t H := by
    refine ⟨bh, th, hull.2.1, hull.2.2.1, ?_⟩
    intro Y by' ty cY
    exact hull.2.2.2 Y (fun x h => ((un x).mp h).elim (by' x) (ty x)) cY
  refine ⟨H, t, sk.elementary hull.2.1 hull.2.2.1, sk.small_hull C hw above card us hull,
    fun i => bh _ ((bspec _).mpr ⟨i.succ, push_succ u params i⟩), tc, ?_⟩
  exact eq t H tx (refineClosed t tx closed) seed

/-- Every element of a tower condition has the correct size, also
for the full tower where the size bound is not built into the carrier. -/
theorem condition_small (C : M.Models ZFC) (hw : M.IsOmega ω)
    (above : M.mem ω δ) (reg : M.IsRegularCardinal I δ)
    (strong : M.IsStrongLimitCardinal I δ) (rank : V_d I δ V)
    (carrier : Carrier I k ω V P) (cp : M.mem c P) :
    ∀ t, M.mem t c → Small I k ω δ t := by
  intro t tc
  cases k with
  | countable => exact ((carrier c).mp cp).2 t tc
  | full =>
    have cv := (carrier.refines.valid c cp).1
    have hereditary := ZFC.inaccessible_hereditary_l I C hw above reg strong rank
    obtain ⟨ν, hn, size⟩ := ZF.hmem_size_l I (ZFC.models_zf_l C)
      ((hereditary t).mp (v_transitive_l I rank c cv t tc))
    exact strict_of_bound (ZFC.models_zf_l C) reg.isCardinal hn size

/-- Both versions of predensity are the actual upstream tower predicates. -/
def TowerPredense (I : 𝒞.Interpretation M) (k : Kind) (ω V E : M.Domain) : Prop :=
  match k with
  | .full => Ft_predense_d I ω V E
  | .countable => Ct_predense_d I ω V E

theorem TowerPredense.common (pred : TowerPredense I k ω V E)
    (carrier : Carrier I k ω V P) {a : M.Domain} (ap : M.mem a P) :
    ∃ b c, M.mem b E ∧ M.mem b P ∧ M.mem c P ∧ Ft_le_d c a ∧ Ft_le_d c b := by
  cases k with
  | full =>
    obtain ⟨b, be, hb, c, hc, ca, cb⟩ := pred a ((carrier a).mp ap)
    exact ⟨b, c, be, (carrier b).mpr hb, (carrier c).mpr hc, ca, cb⟩
  | countable =>
    obtain ⟨b, be, hb, c, hc, ca, cb⟩ := pred a ((carrier a).mp ap)
    exact ⟨b, c, be, (carrier b).mpr hb, (carrier c).mpr hc, ca, cb⟩

section Target
variable (C : M.Models ZFC)
local notation "I₀" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
variable {κ a f W : M.Domain}

/-- If κ moves to δ and all of Vκ is fixed, the ordinals of the image
below δ are already below κ. No good-set or cutoff assumption is used. -/
theorem image_below (rank : V_d I₀ κ R)
    (crit : M.PairMember I₀ κ δ f)
    (reflects : ∀ x y u v, M.PairMember I₀ x y f → M.PairMember I₀ u v f →
      M.mem y v → M.mem x u)
    (fixed : ∀ x, M.mem x R → M.PairMember I₀ x x f)
    (fn : M.IsSetFunction I₀ f)
    {x y : M.Domain} (edge : M.PairMember I₀ x y f) (h : M.mem y δ) : M.mem y κ := by
  have hx := reflects _ _ _ _ edge crit h
  have hxr := ZF.v_ordinal_mem_l I₀ (ZFC.models_zf_l C) rank hx
  exact (fn.2 x x y (fixed x hxr) edge) ▸ hx

/-- Target argument with one additional named operation u. The witness
is the actual trace of H; no requirement that u belong to that trace. -/
theorem target_witness (hw : M.IsOmega ω)
    (above : M.mem ω δ) (reg : M.IsRegularCardinal I₀ δ)
    (strong : M.IsStrongLimitCardinal I₀ δ)
    (vr : V_d I₀ κ R) (rank : V_d I₀ δ V)
    (rb : Sub M R B) (vw : Sub M V W)
    (wa : M.mem W A) (trans : M.TransitiveSet A)
    (sk : SkolemGraph I₀ ω A D T G r) (tuples : Fseq_space_d I₀ ω A L)
    (prod : M.IsCartesianProduct I₀ D T L)
    (carrier : Carrier I₀ k ω V P) (pred : TowerPredense I₀ k ω V E)
    (ap : M.mem a P) (ua : Support M a B)
    (fa : M.mem f A) (fn : M.IsSetFunctionFromTo I₀ f B W)
    (crit : M.PairMember I₀ κ δ f)
    (reflects : ∀ x y u v, M.PairMember I₀ x y f → M.PairMember I₀ u v f →
      M.mem y v → M.mem x u)
    (fixed : ∀ x, M.mem x R → M.PairMember I₀ x x f)
    {u : M.Domain} (ua' : M.mem u A) :
    ∃ m H N, M.mem m a ∧ Elem M r A H ∧ M.mem u H ∧ Trace M H W N ∧
      Elem M r W N ∧ Small I₀ k ω δ N ∧
      (∀ J, (∀ y, M.mem y J ↔ ∃ x, M.mem x m ∧ M.PairMember I₀ x y f) →
        EndExt M δ (V_d I₀) N J) ∧ Ch_capture_d E N := by
  let Z := ZFC.models_zf_l C
  let K := ZF.modelsKP Z
  obtain ⟨b, q, be, bp, qp, qa, qb⟩ := pred.common carrier ap
  obtain ⟨qv, U, S', uq, stat⟩ := carrier.refines.valid q qp
  obtain ⟨bv, Db, _, ub, _⟩ := carrier.refines.valid b bp
  obtain ⟨bu, proj⟩ := ft_le_read_l Z.1 uq ua qa
  have wa' : Sub M W A := trans W wa
  have tv := v_transitive_l I₀ rank
  have inside : Sub M U A := by
    intro x hx
    obtain ⟨z, zq, xz⟩ := (uq x).mp hx
    exact wa' x (vw x (tv z (tv q qv z zq) x xz))
  let params : Fin 4 → M.Domain := push f (push W (push b (fun _ => u)))
  have ha : ∀ i, M.mem (params i) A :=
    push_mem fa (push_mem wa (push_mem (wa' b (vw b bv)) (fun _ => ua')))
  have kb := fn.input_mem_of_pairMember crit
  obtain ⟨H, t, eh, sh, par, tq, ht⟩ := stationary_model C hw above reg.isCardinal
    sk tuples prod stat inside ⟨κ, bu _ kb⟩
    (condition_small C hw above reg strong rank carrier qp) params ha
  obtain ⟨m, ma, tm⟩ := proj t tq
  have hm : Trace M H B m := Sp_inter_d.comp_l bu ht tm
  obtain ⟨N, hn⟩ := KP.intersection_exists_d K H W
  have tr : Trace M H W N := hn
  refine ⟨m,H,N,ma,eh,par 3,tr,eh.trace wa' (par 1) tr,sh.mono Z tr.left,
    fun J image => ⟨?_, ?_⟩, ?_⟩
  · intro y yj
    obtain ⟨x, xm, edge⟩ := (image y).mp yj
    exact (tr y).mpr ⟨graph_value_mem K eh trans (hm.left x xm) (par 0) fn.1 edge,
      fn.output_mem_of_pairMember edge⟩
  · rintro x ⟨β, βj, βδ, U', vu, xu⟩ xn
    obtain ⟨α, _, αβ⟩ := (image β).mp βj
    have βκ := image_below C vr crit reflects fixed fn.1 αβ βδ
    have xr := v_transitive_l I₀ vr U' (ZF.v_mem_l I₀ Z vu vr βκ) x xu
    exact (image x).mpr ⟨x, (hm x).mpr ⟨tr.left x xn, rb x xr⟩, fixed x xr⟩
  · have hq : Captures M H q := ⟨U, t, uq, ht, tq⟩
    have hb := (captures_iff (X := H) (M := M) (p := b) (S := Db) ub).mpr
      ⟨par 2, hq.weaken qb Z.1⟩
    have bw : sub (towerSupport M b) (members M W) := by
      rintro x ⟨z, zb, xz⟩
      exact vw x (tv z (tv b bv z zb) x xz)
    refine capture_iff_meets.mpr ⟨b, be, ?_⟩
    rw [members_trace tr]
    exact hb.restrict (vw b bv) bw

/-- Target-side contradiction in Claim 2.8.1.

B = V(κ+1), W = V(δ+1), δ = j(κ), E = j(antichain), f = j restricted to B.
The old stationary family a, not j(a), must be a condition in the target.
The remaining embedding input `moved` is the transfer of badness together
with j(m) = j[m] for small m. No elementary submodel capturing c or b,
nor preservation of the old cutoff, is among the hypotheses. -/
theorem target_contradiction (hw : M.IsOmega ω)
    (above : M.mem ω δ) (reg : M.IsRegularCardinal I₀ δ)
    (strong : M.IsStrongLimitCardinal I₀ δ)
    (vr : V_d I₀ κ R) (rank : V_d I₀ δ V)
    (rb : Sub M R B) (vw : Sub M V W)
    (wa : M.mem W A) (trans : M.TransitiveSet A)
    (sk : SkolemGraph I₀ ω A D T G r) (tuples : Fseq_space_d I₀ ω A L)
    (prod : M.IsCartesianProduct I₀ D T L)
    (carrier : Carrier I₀ k ω V P) (pred : TowerPredense I₀ k ω V E)
    (ap : M.mem a P) (ua : Support M a B)
    (fa : M.mem f A) (fn : M.IsSetFunctionFromTo I₀ f B W)
    (crit : M.PairMember I₀ κ δ f)
    (reflects : ∀ x y u v, M.PairMember I₀ x y f → M.PairMember I₀ u v f →
      M.mem y v → M.mem x u)
    (fixed : ∀ x, M.mem x R → M.PairMember I₀ x x f)
    (moved : ∀ m, M.mem m a → ∃ J, (∀ y, M.mem y J ↔
      ∃ x, M.mem x m ∧ M.PairMember I₀ x y f) ∧ ¬Good I₀ k ω δ r W E J) :
    False := by
  obtain ⟨m,_,N,ma,_,_,_,en,sn,ext,cap⟩ := target_witness C hw above reg strong vr rank
    rb vw wa trans sk tuples prod carrier pred ap ua fa fn crit reflects fixed fa
  obtain ⟨J, image, bad⟩ := moved _ ma
  exact bad ⟨N,en,sn,ext J image,cap⟩

end Target
end UltimateL.CaptureModel
