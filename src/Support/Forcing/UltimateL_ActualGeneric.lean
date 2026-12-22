import UltimateL_PredenseTransfer

/-!
# Lemma 2.15 on the named posets

The input from 2.8 is only an extension capturing a given predense set
in an individual side condition. The generic filter in the collapse,
its actual directedness, and capture of the initial condition are derived.
-/

namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim
open UltimateL.CaptureModel
open UltimateL.CollapseTrace
open UltimateL.GenericCriterion

universe u v

variable {D : Structure.{u}} {M : Structure.{v}} (C : D.Models ZFC)
  {a : Parameters D} (na : Nonempty {x // D.mem x a.thetaRank})
  {j : M.Domain → (rt_model_l a.thetaRank na).Domain}
  (pe : Pe_d (M := M) (N := rt_model_l a.thetaRank na) j)
  (c : M.Models ZFC) (n : (rt_model_l a.thetaRank na).Models ZF)
  {p δ ω v r E b : M.Domain} {P R X : D.Domain} {K : D.Domain → Prop}
local notation "V" => rt_model_l a.thetaRank na
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "Zc" => ZFC.models_zf_l c
local notation "Ic" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l c))
local notation "G" => Induced M (rt_model_l a.thetaRank na) j p

include pe c
theorem ground_seed (data : a.RankData I)
    (range : ∀ x, (∃ t, j t = x) ↔ unionK D K x.val) (bp : M.mem b p)
    (cap : towerMember D (j b).val
      (Capture.trace (unionK D K) (towerSupport D (j b).val))) : G b := by
  obtain ⟨t,tb,read⟩ := cap
  have tr := v_transitive_l I data.middleRank
  let t' : (V).Domain := ⟨t,tr _ (j b).property _ tb⟩
  obtain ⟨U,un⟩ := KP.exists_union (ZF.modelsKP Zc) b
  have hu : M.IsUnionOf U b := un
  refine ⟨bp,U,hu,?_⟩
  rw [← seed_image pe hu]
  refine ⟨t',tb,fun x => (read x.val).trans (and_congr (range x).symm ?_)⟩
  exact ⟨fun ⟨z,zb,xz⟩ => ⟨⟨z,tr _ (j b).property _ zb⟩,zb,xz⟩,
    fun ⟨z,zb,xz⟩ => ⟨z.val,zb,xz⟩⟩

include n
theorem local_meets (data : a.RankData I)
    (range : ∀ x, (∃ t, j t = x) ↔ unionK D K x.val)
    (sg : CapturesAll a I (unionK D K))
    (jw : (j ω).val = a.omega) (jv : (j v).val = a.towerRank)
    (tower : Tower Ic a.kind ω δ v p r) (ma : Maximal M p r p E) :
    ∃ b, M.mem b E ∧ G b := by
  obtain ⟨pred,sub⟩ := ground_predense C na pe c n data jw jv tower ma
  obtain ⟨x,xe,xu,cap⟩ := sg _ pred sub ((range (j E)).mp ⟨E,rfl⟩)
  let x' : (V).Domain := ⟨x,v_transitive_l I data.middleRank _ (j E).property _ xe⟩
  obtain ⟨b,hb⟩ := (range x').mpr xu
  have be := (mem_iff pe b E).mpr (hb.symm ▸ (show (V).mem x' (j E) from xe))
  exact ⟨b,be,ground_seed C na pe c data range (ma.1.1 b be).1 (by rw [hb];exact cap)⟩

theorem local_generic (std : Omega_std_d a.omega) (data : a.RankData I)
    (range : ∀ x, (∃ t, j t = x) ↔ unionK D K x.val)
    (sg : CapturesAll a I (unionK D K))
    (jw : (j ω).val = a.omega) (jv : (j v).val = a.towerRank)
    (tower : Tower Ic a.kind ω δ v p r) :
    Generic_d M p r p G := by
  have acc (x : D.Domain) (h : Acc D.mem x) :
      ∀ y : (V).Domain, y.val = x → Acc (V).mem y := by
    induction h with
    | intro x _ ih =>
      intro y eq
      subst x
      exact Acc.intro y (fun z h => ih z.val h z rfl)
  have wa := acc a.omega ((std_omega_acc_iff_l (ZF.modelsKP Z) data.towerData.omega).mpr std)
    (j ω) jw
  have hits (E) (ma : Maximal M p r p E) := local_meets C na pe c n data range sg jw jv tower ma
  obtain ⟨A,ma,_⟩ := maximal_in_dense c tower.order (E := p)
    (fun q hq hn => ⟨q,below_refl_l tower.order hq hn,hq⟩)
  obtain ⟨x,_,gx⟩ := hits A ma
  refine generic_of_maximal c tower.order ?_ ⟨x,gx⟩ ?_ ?_ hits
  · intro q hq
    exact ⟨hq.1,fun h => KP.mem_irrefl_d (ZF.modelsKP Zc) p (h ▸ hq.1)⟩
  · intro q t gq tp qt
    exact induced_upward pe (ZF.modelsKP n) (ZF.modelsKP Zc) gq tp
      ((tower.graph q t).mp qt).2.2
  · intro q t gq gt
    have car : Ft_carrier_d Ic ω v p ∨ Ct_carrier_d Ic ω v p := by
      have h := tower.carrier
      cases e : a.kind <;> rw [e] at h
      · exact .inl h
      · exact .inr h
    obtain ⟨s,gs,sq,st⟩ := induced_directed pe (ZF.modelsKP n) Zc tower.omega wa tower.limit
      tower.rank car gq gt
    exact ⟨s,gs,(tower.graph s q).mpr ⟨gs.1,gq.1,sq⟩,(tower.graph s t).mpr ⟨gs.1,gt.1,st⟩⟩

theorem lemma_2_15_native (std : Omega_std_d a.omega) (data : a.RankData I)
    (side : Side a I P R) (gen : Generic_d D P R P K) (lift : CaptureLift a I)
    (range : ∀ x, (∃ t, j t = x) ↔ unionK D K x.val)
    (jp : (j p).val = a.tower) (cut : (j δ).val = a.delta) :
    ∃ ω v r, (j ω).val = a.omega ∧ (j v).val = a.towerRank ∧
      Tower Ic a.kind ω δ v p r ∧ Generic_d M p r p G := by
  obtain ⟨w,t,r,jw,jt,tow⟩ := local_tower C na pe c n data jp cut
  exact ⟨w,t,r,jw,jt,tow,local_generic C na pe c n std data range
    (corollary_2_9_native C data side gen lift) jw jt tow⟩

omit n in
theorem initial_in_induced (data : a.Data I) (side : Side a I P R) (gen : Generic_d D P R P K)
    (range : ∀ x, (∃ t, j t = x) ↔ unionK D K x.val)
    (jp : (j p).val = a.tower) (kx : K X) (cap : Captures D X a.p) :
    ∃ b, (j b).val = a.p ∧ G b := by
  obtain ⟨inU,h⟩ := captured_parameter C data side gen kx cap
  let q : (V).Domain := ⟨a.p,v_transitive_l I data.middleRank _
    (show D.mem a.tower a.thetaRank from jp ▸ (j p).property) _ data.condition⟩
  obtain ⟨b,eq⟩ := (range q).mpr inU
  have jb : (j b).val = a.p := congrArg Subtype.val eq
  have bp := (mem_iff pe b p).mpr
    (show D.mem (j b).val (j p).val from by rw [jb,jp];exact data.condition)
  exact ⟨b,jb,ground_seed C na pe c data.toRankData range bp (by rw [jb];exact h)⟩

end UltimateL.CoveringInternal
