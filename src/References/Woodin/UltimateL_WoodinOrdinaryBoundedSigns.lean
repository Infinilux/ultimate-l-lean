import UltimateL_WoodinCodedGateProjection
import UltimateL_WoodinCodedGateLaws

/-! # Capture a signed ordinary projection of an arbitrary UB set
The initial weak measured chart comes from authenticated absorption and
ground proper-class Woodins, not from an extra representation hypothesis.
-/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.LevySolovay
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ K P U κ Ω Q F W : M.Domain} {G : M.Domain → Prop}
  (high : Levy Z w δ K P U) (g : Generic_d M P U P G)
local_alias "O" => Levy.poset Z high
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l O Z g
local_alias "CE" => preserves_zfc_l O C g
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
variable (e : FullMap M E) (ground : ∀ a, Gval_d M P U P G a (e.map a))

include ground in
private theorem capture_sign {a H Y A T S V c b T' S' D D' : E.Domain}
    (hw : M.IsOmega w) (wδ : M.mem w δ) (reg : M.IsRegularCardinal I δ)
    (sl : M.IsStrongLimitCardinal I δ)
    (chart : SignedOldChart C O g e w κ Ω Q F W a H Y A T S V c b T' S')
    (nodes : ∀ v, E.mem v D' ↔ E.mem v (e.map F) ∧ ∃ p, E.mem p D ∧ Fseq_recode_d J b p v)
    (tree : Tree_d (e.map F) D')
    (good : ∀ x, Fn0_d (e.map w) (e.map w) x → Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) D' x →
      Td_measured_projection_d (e.map w) H Y D V x) :
    ∃ α, M.mem α δ ∧ ∃ K₀ P₀ U₀, Levy Z w α K₀ P₀ U₀ ∧
      let J₀ := fun p => M.mem p P₀ ∧ G p
      let N := extension_l M Z P₀ U₀ P₀ J₀
      Generic_d M P₀ U₀ P₀ J₀ ∧
      ∃ (j : FullMap M N) (i : FullMap N E),
        (∀ t, Gval_d M P₀ U₀ P₀ J₀ t (j.map t)) ∧ (∀ t, i.map (j.map t) = e.map t) ∧
        ∃ R, Tree_d (j.map F) R ∧ ∀ x, Fn0_d (e.map w) (e.map w) x →
          (Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (i.map R) x ↔
           Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) D' x) := by
  have ext := Z.1
  obtain ⟨wordSet,ws⟩ := ZF.fseq_space_exists_l I Z hw Ω
  obtainₛ B,bound := ⟪𝒫(wordSet)⟫
  obtainₛ B₀,pB := ⟪W × B⟫ using I
  have hwE := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZE) hw
  have fsE := image_fseq_l Z ZE e.map e.inj e.full hw hwE chart.words
  have wsE := image_fseq_l Z ZE e.map e.inj e.full hw hwE chart.realWords
  have pairE := image_product_l (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE)) e.map e.inj e.full chart.pair
  have boundE := image_product_l (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE)) e.map e.inj e.full pB
  obtain ⟨o,empty,ow⟩ := hw.1.1
  have oB := (bound o).mpr (fun y hy => (empty y hy).elim)
  have emptyE v (h : E.mem v (e.map o)) : False := by
    obtain ⟨v,hv,_⟩ := (e.full o v).mp h
    exact empty v hv
  obtain ⟨I₀,t,pr,fn,ran⟩ := chart.gates
  obtain ⟨L,sub,num,clean,large⟩ := select_coded_gates CE (w := e.map w) (Ω := e.map Ω) (Q := e.map Q)
    (T := D') (c := c) emptyE (e.mem.mpr oB) pr boundE ⟨t,fn,ran⟩
  obtain ⟨α,aδ,K₀,P₀,U₀,low,gh,j,i,jg,comm,L₀,idL⟩ :=
    capture_countable_family C high g e ground hw wδ reg sl sub num
  let ZN := preserves_zf_l (Levy.poset Z low) Z gh
  obtain ⟨R,tr,gen⟩ := generated_subtree_exists ZN (j.map w) (j.map Ω) (j.map Q) (j.map F) (j.map W) (j.map B) L₀
  have genE := generated_subtree_image ZN ZE i gen
  simp only [comm,idL] at genE
  have subR : E.MemberSubset (i.map R) D' := by
    intro v hv
    obtain ⟨vF,d,_,vd,n,nw,fd,s,_,fs,h,_,sh,y,yh,fy,zip⟩ := (genE v).mp hv
    exact tree.2 d (clean s h sh n nw fs y yh fy d fd zip) v vF vd
  refine ⟨α,aδ,K₀,P₀,U₀,low,gh,j,i,jg,comm,R,tr,fun x fx => ⟨?_,?_⟩⟩
  · rintro ⟨y,fy,path,px⟩
    exact ⟨y,fy,fun v vf vy => subR v (path v vf vy),px⟩
  · intro yes
    apply project_through_generators CE hwE pairE fsE wsE chart.code.1 genE _ fx (good x fx yes)
    intro s ν n X A₀ νV lit
    apply large s ν ((wsE s).mpr ⟨n,lit.1,fn0_function_l (ZF.modelsKP ZE) lit.2.1⟩) νV
    exact gate_from_old_basis C O g e ws bound chart.adapter fsE nodes chart.lifts νV lit

include ground in
/-- Both signs of an arbitrary UB set in the full inaccessible-height
ordinary Lévy extension have trees in proper bounded stages, whose
projections are exact on *all* full-extension reals. The old alphabet is
the same for both; the two bounded stages are not asserted to coincide. -/
theorem ordinary_bounded_signed_projections (pc : Wd_proper_d I)
    (hw : M.IsOmega w) (wδ : M.mem w δ) (reg : M.IsRegularCardinal I δ)
    (sl : M.IsStrongLimitCardinal I δ) {r a : E.Domain} (real : Baire_d J (e.map w) r)
    (sub : E.MemberSubset a r) (ub : UniversalBaire (M := E) (e.map w) r a) :
    ∃ Ω Q F, M.IsOrdinal Ω ∧ M.IsCartesianProduct I Q w Ω ∧ Fseq_space_d I w Q F ∧
      ∀ positive : Bool, ∃ α, M.mem α δ ∧ ∃ K₀ P₀ U₀, Levy Z w α K₀ P₀ U₀ ∧
        let J₀ := fun p => M.mem p P₀ ∧ G p
        let N := extension_l M Z P₀ U₀ P₀ J₀
        Generic_d M P₀ U₀ P₀ J₀ ∧ ∃ (j : FullMap M N) (i : FullMap N E),
          (∀ t, Gval_d M P₀ U₀ P₀ J₀ t (j.map t)) ∧ (∀ t, i.map (j.map t) = e.map t) ∧
          ∃ R, Tree_d (j.map F) R ∧ ∀ x, Fn0_d (e.map w) (e.map w) x →
            (Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (i.map R) x ↔
              if positive then E.mem x a else ¬ E.mem x a) := by
  obtain ⟨μ,card,eq⟩ := ZFC.cardinal_rep_l I C P
  obtain ⟨k,bij⟩ := eq.symm Z I
  obtain ⟨t,mt⟩ := KP.exists_pair (ZF.modelsKP Z) μ w
  obtain ⟨κ,V,rank,tV⟩ := ZF.v_cover_l I Z t
  have μκ := ZF.v_ordinal_height_l Z rank card.1 (v_transitive_l I rank t tV μ ((mt μ).mpr (.inl rfl)))
  have wκ := ZF.v_ordinal_height_l Z rank (hw.isOrdinal (ZF.modelsKP Z))
    (v_transitive_l I rank t tV w ((mt w).mpr (.inr rfl)))
  obtain ⟨Ω,Q,F,W,H,Y,L,T,S,V₀,c,b,T',S',chart⟩ := ordinary_signed_old_chart C O g e ground pc hw
    (v_ordinal_l I rank) wκ μκ bij.1 real sub ub
  refine ⟨Ω,Q,F,chart.ordinal,chart.pair,chart.words,fun positive => ?_⟩
  cases positive with
  | true =>
    obtain ⟨α,lt,K₀,P₀,U₀,low,gen,j,i,gr,comm,R,rT,law⟩ := capture_sign C high g e ground hw wδ reg sl
      chart chart.nodePos chart.codedPositive (fun x fx p => (chart.signs x fx).2.2.1.mp ((chart.signs x fx).1.mp p))
    exact ⟨α,lt,K₀,P₀,U₀,low,gen,j,i,gr,comm,R,rT,fun x fx => (law x fx).trans (chart.signs x fx).1⟩
  | false =>
    obtain ⟨α,lt,K₀,P₀,U₀,low,gen,j,i,gr,comm,R,rT,law⟩ := capture_sign C high g e ground hw wδ reg sl
      chart chart.nodeNeg chart.codedNegative (fun x fx p => (chart.signs x fx).2.2.2.mp ((chart.signs x fx).2.1.mp p))
    exact ⟨α,lt,K₀,P₀,U₀,low,gen,j,i,gr,comm,R,rT,fun x fx => (law x fx).trans (chart.signs x fx).2.1⟩

end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
