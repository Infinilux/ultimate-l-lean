import UltimateL_WoodinNumberedRankComplement
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureProjection

/-! # A projected negation on the numbered-tree fragment
Build the actual negative tree before choosing the parameter row, then
move the existential witness into the internal projection coordinate.
Both the lower and upper model may use all their respective real rows. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Pmax Relative
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
universe u

private theorem numbered_binder_read {D : Structure.{u}} (W : D.Models ZF)
    {w N X A Q F T Q' F' S : D.Domain} {n : Nat} {φ : Rt_form_m (n+1)}
    (digits : Npair_d (kp_pair_l (ZF.modelsKP W)) w N) (ba : Baire_d (kp_pair_l (ZF.modelsKP W)) w X)
    (compiled : ∀ (a : Fin (n+1) → D.Domain) t, Kq_raw_d (kp_pair_l (ZF.modelsKP W)) w N a t →
      (Tp_projection_d (kp_pair_l (ZF.modelsKP W)) w w Q F T t ↔ Rt_truth_d A X φ a))
    (semantic : ∀ t, Fn0_d w w t → (Tp_projection_d (kp_pair_l (ZF.modelsKP W)) w w Q' F' S t ↔
      ∃ y r, Fn0_d w w y ∧ Rp_d (kp_pair_l (ZF.modelsKP W)) N t y r ∧
        Tp_projection_d (kp_pair_l (ZF.modelsKP W)) w w Q F T r))
    (v : Fin n → D.Domain) r (raw : Kq_raw_d (kp_pair_l (ZF.modelsKP W)) w N v r) :
    Tp_projection_d (kp_pair_l (ZF.modelsKP W)) w w Q' F' S r ↔ Rt_truth_d A X (.existsR φ) v := by
  let kp := ZF.modelsKP W
  let L := kp_pair_l kp
  refine (semantic r raw.real_l.1).trans ⟨?_,?_⟩
  · rintro ⟨y,t,fy,rp,hit⟩
    have ft := fn0_of_function_l kp (hit.elim fun _ b => b.2.2.1)
    have row : Kq_raw_d L w N (Fin.cases y v) t := ⟨ft,fy,r,raw,rp⟩
    exact ⟨y,(ba.2 y).mpr (fn0_function_l kp fy),(compiled _ _ row).mp hit⟩
  · rintro ⟨y,yX,truth⟩
    have fy := fn0_of_function_l kp ((ba.2 y).mp yX)
    obtain ⟨t,ft,rp⟩ := rp_exists_l L W digits (fn0_function_l kp raw.real_l.1) (fn0_function_l kp fy)
    have row : Kq_raw_d L w N (Fin.cases y v) t := ⟨fn0_of_function_l kp ft,fy,r,raw,rp⟩
    exact ⟨y,t,fy,rp,(compiled _ _ row).mpr truth⟩


section
variable {M E : Structure.{u}} (CM : M.Models ZFC) (CE : E.Models ZFC) (j : FullMap M E)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "ZE" => ZFC.models_zf_l CE
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)

/-- Shared `∃y ¬φ` from one actual shared, numbered tree for φ. In
particular the numbered tree can be a tree for a positive matrix with
its own inner existential real quantifiers, not just a predicate atom. -/
theorem raw_shared_exists_negative_of_numbered {w Q F T e κ N A R : M.Domain} {B S : E.Domain}
    {n : Nat} {φ : Rt_form_m (n+1)}
    (digits : Npair_d I w N) (ba : Baire_d I w R) (be : Baire_d J (j.map w) S)
    (words : Fseq_space_d I w Q F) (tree : Tree_d F T)
    (number : M.IsSetInjectionFromTo I e T w)
    (card : M.IsUncountableCardinal I w κ) (cardE : E.IsUncountableCardinal J (j.map w) (j.map κ))
    (base : ∀ (a : Fin (n+1) → M.Domain) t, Kq_raw_d I w N a t →
      (Tp_projection_d I w w Q F T t ↔ Rt_truth_d A R φ a))
    (upper : ∀ (a : Fin (n+1) → E.Domain) t, Kq_raw_d J (j.map w) (j.map N) a t →
      (Tp_projection_d J (j.map w) (j.map w) (j.map Q) (j.map F) (j.map T) t ↔ Rt_truth_d B S φ a)) :
    HcRawSharedTree CM ZE j w N A R B S (.existsR (.neg φ)) := by
  obtain ⟨Q',F',T',p,f,t,sign⟩ := fixed_negative_tree_of_numbered_positive Z ba.1 words tree number (κ := κ)
  let id := FullMap.identity M
  have negBase (v : Fin (n+1) → M.Domain) r (raw : Kq_raw_d I w N v r) :
      Tp_projection_d I w w Q' F' T' r ↔ Rt_truth_d A R (.neg φ) v :=
    (sign M CM id card r raw.real_l.1).trans (not_congr (base v r raw))
  have negUpper (v : Fin (n+1) → E.Domain) r (raw : Kq_raw_d J (j.map w) (j.map N) v r) :
      Tp_projection_d J (j.map w) (j.map w) (j.map Q') (j.map F') (j.map T') r ↔
        Rt_truth_d B S (.neg φ) v :=
    (sign E CE j cardE r raw.real_l.1).trans (not_congr (upper v r raw))
  obtain ⟨D,K,L,g,letters⟩ := rq_proj_letters_l Z p digits
  obtain ⟨G,gs⟩ := ZF.fseq_space_exists_l I Z ba.1 L
  obtain ⟨S',st,pull⟩ := td_fiber_tree_image_l Z f gs t letters.bij
  have dg := kq_digits_image_l Z ZE j.map j.inj j.full digits
  have lE := letters.image_l Z ZE j.map j.inj j.full
  have pE := image_tree_pullback_l Z ZE j.map j.inj j.full letters.bij.1.1 f pull
  have fsE := image_fseq_l Z ZE j.map j.inj j.full ba.1 be.1 f
  have gsE := image_fseq_l Z ZE j.map j.inj j.full ba.1 be.1 gs
  exact ⟨K,L,G,S',letters.new,gs,st,
    numbered_binder_read Z digits ba negBase (fun _ fx => letters.projection_l Z ba.1 f gs pull fx),
    numbered_binder_read ZE dg be negUpper (fun _ fx => lE.projection_l ZE be.1 fsE gsE pE fx)⟩

#print axioms raw_shared_exists_negative_of_numbered
end
end UltimateL.Intro.WeakCollapse
