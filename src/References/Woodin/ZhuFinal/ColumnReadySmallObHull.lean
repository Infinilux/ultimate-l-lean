import ColumnReadyBoundedRelativeMember
import YesMetaZFC.SetTheory.InnerModel.OD.Brackets
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.RouteUniform
variable {M : Structure.{0}} (ZC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l ZC
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2400000

/-- This is a SINGLE actual formula; uniqueness is explicitly asserted
in the model that reads the formula. -/
noncomputable def vp_ob_base_m : Formula 1 3 := ob_eval_m .newest (.bound 1) (.bound 2)
theorem vp_ob_base_closed : vp_ob_base_m.FreeClosed := ob_eval_m_freeClosed _ _ _ rfl rfl rfl
noncomputable def vp_ob_body_m : Formula 1 4 :=
  vp_ob_base_m.bind (fun i=>[.bound 1,.bound 2,.newest].get i)
theorem vp_ob_body_closed : vp_ob_body_m.FreeClosed :=
  (Definitional.Formula.freeClosed_bind_iff_of_closed _ (fun i=>Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j=>j.elim0))) i) _).mpr vp_ob_base_closed
noncomputable def vp_ob_test_m : Formula 1 3 :=
  .conj (KP.ord0_m .newest)
    (.forallE (.iff vp_ob_body_m (Formula.extensionalEq .newest (.bound 3))))

theorem vp_ob_test_closed : vp_ob_test_m.FreeClosed := by
  exact ⟨KP.ord0_m_freeClosed _ rfl,vp_ob_body_closed,by decide⟩

theorem vp_ob_test_truth {q p a : M.Domain}
    (hq : Ob_eval_d J q p a) :
    Formula.satisfies (⟨fun i=>[q,p,a].get i,fun _=>p⟩ : Env M 3) vp_ob_test_m := by
  obtain ⟨F,od,_,_⟩ := hq
  have oq := od_eval_ordinal_l J Z od
  let ρ : Env M 3 := ⟨fun i=>[q,p,a].get i,fun _=>p⟩
  change Formula.satisfies ρ vp_ob_test_m
  have unique b : Ob_eval_d J q p b ↔ b=a :=
    ⟨fun hb=>ob_eval_unique_l J Z hb ⟨F,od,‹M.IsSetFunction J F›,‹M.PairMember J p a F›⟩,
      fun eq=>eq.symm ▸ ⟨F,od,‹M.IsSetFunction J F›,‹M.PairMember J p a F›⟩⟩
  have read b : Formula.satisfies (ρ.push b) vp_ob_body_m↔Ob_eval_d J q p b := by
    rw [vp_ob_body_m,Formula.satisfies_bind,vp_ob_base_m,ob_eval_sat_l J Z.1]
    rfl
  simp only [vp_ob_test_m,Formula.satisfies_conj_iff,Formula.satisfies_forall_iff,
    Formula.satisfies_iff_iff,KP.ord0_sat_l K,Formula.satisfies_extensionalEq_iff_eq Z.1,
    Definitional.Term.eval_newest]
  exact ⟨oq,fun b=>(read b).trans (unique b)⟩

/-- A genuine small Ready copy of a defining rank model. All seed,
parameter, and chosen object are fixed; the ordinal decoder q may
collapse. Uniqueness is preserved as part of the actual formula. -/
theorem vp_small_ob_ready_hull {w κ S p a C : M.Domain}
    (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal J w κ)
    (_st : M.TransitiveSet S) (all : ∀y,La_d S y)
    (ct : M.TransitiveSet C) (sc : M.mem S C) (pc : M.mem p C)
    (ac : M.mem a C) (small : M.CardinalLessOrEqual J C κ)
    (ob : Ob_d p a) :
    ∃B q,M.TransitiveSet B∧M.CardinalLessOrEqual J B κ∧
      ∃ sb : M.mem S B, ∃ pb : M.mem p B, ∃ ab : M.mem a B, ∃ qb : M.mem q B,
      GhReadyAt (M:=M) S B sb∧
        Formula.satisfies (⟨fun i=>[⟨q,qb⟩,⟨p,pb⟩,⟨a,ab⟩].get i,fun _=>⟨S,sb⟩⟩ :
          Env (rt_model_l B ⟨⟨S,sb⟩⟩) 3) vp_ob_test_m := by
  obtain ⟨q,hq⟩ := (ob_code_l J Z).mp ob
  have ready : GhReady_d S := ⟨jensen_ready_of_self Z all,all_jensen_values_of_zf Z,gh_has_basis_of_zf Z⟩
  obtain ⟨A,pair⟩ := KP.exists_pair K C q
  let test : Lr_formula := ⟨1,ghReady_m .newest,ghReady_m_freeClosed _ rfl⟩
  let defn : Lr_formula := ⟨3,vp_ob_test_m,vp_ob_test_closed⟩
  obtain ⟨α,U,v,_,au,ref⟩ := ZF.lr_finite_l J Z [test,defn] A
  have ut := v_transitive_l J v
  have cu := ut A au C ((pair C).mpr (.inl rfl))
  have qu := ut A au q ((pair q).mpr (.inr rfl))
  have su := ut C cu S sc
  have pu := ut C cu p pc
  have xu := ut C cu a ac
  obtain ⟨L,ins⟩ := KP.exists_insert K C q
  have sub : M.MemberSubset L U := fun z zl=>((ins z).mp zl).elim (ut C cu z) (fun eq=>eq.symm ▸ qu)
  have ls := ZF.infinite_insert_l J Z hw inf small ins
  obtain ⟨c,R,model,mem⟩ := smdl_membership_l J Z (X:=U) ⟨S,su⟩
  let native : Smem_d J c U R := ⟨model,mem⟩
  obtain ⟨N,d,Q,submodel,inc,nc,el⟩ := selem_hull_bound_l J ZC hw inf model sub ls
  obtain ⟨B,F,bt,iso,law⟩ := mc_collapse_l (ZF.models_kpi_l Z)
      ((selem_sigma1_sub_l J Z hw native submodel el).extensional_l Z.1 ut)
  obtain ⟨b,V,j,memB,_,_,inv,el'⟩ := mc_smaps_l Z hw iso (smem_sub_l J native submodel)
  have jF := el'.target_sub_l J Z.1 submodel el
  have pB := iso.bijection_l K
  have insC z (zc : M.mem z C) := inc z ((ins z).mpr (.inl zc))
  have fixed z (zc : M.mem z C) : M.PairMember J z z j := by
    obtain ⟨y,_,zy⟩ := pB.1.1.2.2 z (insC z zc)
    have eq := mc_fixed_transitive_l (ZF.models_kpi_l Z) ct insC zc ((law z y).mp zy).2
    subst y
    exact (inv z z).mpr zy
  have sb := jF.1.1.input_mem_of_pairMember (fixed S sc)
  have pb := jF.1.1.input_mem_of_pairMember (fixed p pc)
  have ab := jF.1.1.input_mem_of_pairMember (fixed a ac)
  obtain ⟨q',qb,qq'⟩ := pB.1.1.2.2 q (inc q ((ins q).mpr (.inr rfl)))
  have qq := (inv q q').mpr qq'
  let η : Env (rt_model_l U ⟨⟨S,su⟩⟩) 1 := ⟨fun _=>⟨S,su⟩,fun _=>⟨S,su⟩⟩
  let ρ : Env (rt_model_l B ⟨⟨S,sb⟩⟩) 1 := ⟨fun _=>⟨S,sb⟩,fun _=>⟨S,sb⟩⟩
  let ηM : Env M 1 := ⟨fun _=>S,fun _=>S⟩
  let ψ := ghReady_m (.newest : Term 1)
  have ψc := ghReady_m_freeClosed (.newest : Term 1) rfl
  have rr : Lr_reflect_d (M:=M) ψ U := ref test (.head _)
  have rr' := (rr ηM (fun _=>su)).mp ((ghReady_sat_l Z.1 ηM .newest).mpr ready)
  have loc := (sc_relative_sat_l ut _ ψ ψc η (ηM.push U) .newest (fun i=>.bound i.succ)
    rfl (fun i=>Fin.cases rfl (fun j=>j.elim0) i)).mp rr'
  have eq := (smem_formula_l J memB _ ψ ρ).trans
      ((smap_source_l J Z hw memB.1 native.1 jF ψ ψc
        ⟨ρ.bound,ρ.free⟩ ⟨η.bound,η.free⟩ (fun _=>fixed S sc)).trans (smem_formula_l J native _ ψ η).symm)
  have rb : GhReadyAt (M:=M) S B sb := (ghReady_sat_l (rt_model_ext_l Z.1 bt _) ρ .newest).mp (eq.mpr loc)
  let ν : Env (rt_model_l B ⟨⟨S,sb⟩⟩) 3 := ⟨fun i=>[⟨q',qb⟩,⟨p,pb⟩,⟨a,ab⟩].get i,fun _=>⟨S,sb⟩⟩
  let ξ : Env (rt_model_l U ⟨⟨S,su⟩⟩) 3 := ⟨fun i=>[⟨q,qu⟩,⟨p,pu⟩,⟨a,xu⟩].get i,fun _=>⟨S,su⟩⟩
  let ξM : Env M 3 := ⟨fun i=>[q,p,a].get i,fun _=>p⟩
  have dr : Lr_reflect_d (M:=M) vp_ob_test_m U := ref defn (.tail _ (.head _))
  have truth := (dr ξM (Fin.cases qu (Fin.cases pu (Fin.cases xu (fun i=>i.elim0))))).mp (vp_ob_test_truth ZC hq)
  have locdef := (sc_relative_sat_l ut _ vp_ob_test_m vp_ob_test_closed ξ (ξM.push U) .newest
    (fun i=>.bound i.succ) rfl (fun i=>Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j=>j.elim0))) i)).mp truth
  have transfer := (smem_formula_l J memB _ vp_ob_test_m ν).trans
    ((smap_source_l J Z hw memB.1 native.1 jF vp_ob_test_m vp_ob_test_closed
      ⟨ν.bound,ν.free⟩ ⟨ξ.bound,ξ.free⟩
      (Fin.cases qq (Fin.cases (fixed p pc) (Fin.cases (fixed a ac) (fun i=>i.elim0))))).trans
      (smem_formula_l J native _ vp_ob_test_m ξ).symm)
  obtain ⟨h,hb⟩ := nc
  obtain ⟨r,rf,_⟩ := ZF.exists_inverseBijection Z J pB
  exact ⟨B,q',bt,ZF.exists_compositionInjection Z J rf hb,sb,pb,ab,qb,rb,transfer.mpr locdef⟩

#print axioms vp_small_ob_ready_hull
end UltimateL.RouteCol

