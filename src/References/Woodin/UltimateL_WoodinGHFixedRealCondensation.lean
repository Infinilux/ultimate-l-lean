import UltimateL_WoodinGHReadyRootsCofinal
import UltimateL_WoodinHCNameForward

/-!
Condense real sets through actual Jensen carriers, without OD.
-/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Levy
open UltimateL.Intro.RankMarker

open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Measure FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z

variable {w R κ A S U Y α X B D F V i T C E q x b : M.Domain}
variable {β η Y₁ W₀ I f g z : M.Domain}

variable {h c θ L : M.Domain} (real : Baire_d J w R)

include real in
set_option maxHeartbeats 1400000 in
/-- Keep the old range on one tagged cylinder and send its complement
to the new object. -/
theorem gh_fixed_adjoin (a : M.Domain)
    (fn : M.IsSetFunctionFromTo J F R U) (onto : M.IsSetSurjectiveOnto J F R U) :
    ∃ L G, (∀ y, M.mem y L ↔ M.mem y U ∨ y = a) ∧ M.IsSetFunctionFromTo J G R L ∧
      M.IsSetSurjectiveOnto J G R L := by
  obtain ⟨f,g,idg⟩ := kc_index_exists_l Z real.1
  obtain ⟨d,dr,c,cr,ne⟩ := UltimateL.Intro.Remark44.distinct Z real
  have rf p (pr : M.mem p R) := fn0_of_function_l K ((real.2 p).mp pr)
  obtainₛ L,inc := ⟪U ∪ {a}⟫
  obtainₛ D,cut := ⟪p ∈ R | ∃ x ∈ R, GhCodePair(w,f,g,x,d,p)⟫
  obtainₛ (point) G,gf,rd := ⟪p ∈ R ↦ y ∈ L |
    (∃ x ∈ R, GhCodePair(w,f,g,x,d,p) ∧ rd_entry0_sat_l(x,y,F)) ∨ (p ∉ D ∧ y = a)⟫ using J
  case value =>
    intro p pr
    by_cases pd : M.mem p D
    · obtain ⟨_,x,xr,xp⟩ := (cut p).mp pd
      obtain ⟨y,yu,xy⟩ := fn.2.2 x xr
      refine ⟨y,(inc y).mpr (.inl yu),.inl ⟨x,xr,xp,xy⟩,?_⟩
      rintro z (⟨u,ur,up,uz⟩ | ⟨no,_⟩)
      · obtain ⟨rfl,_⟩ := gh_codePair_inj Z idg (rf _ xr) (rf _ dr) (rf _ ur) (rf _ dr) xp up
        exact fn.1.2 _ _ _ xy uz
      exact (no pd).elim
    refine ⟨a,(inc a).mpr (.inr rfl),.inr ⟨pd,rfl⟩,?_⟩
    rintro y (⟨u,ur,up,_⟩ | ⟨_,rfl⟩)
    · exact (pd ((cut p).mpr ⟨pr,u,ur,up⟩)).elim
    rfl
  refine ⟨L,G,inc,gf,?_⟩
  intro y yl
  rcases (inc y).mp yl with yu|rfl
  · obtain ⟨x,xr,xy⟩ := onto y yu
    obtain ⟨p,cp⟩ := gh_codePair_exists Z real.1 idg (rf _ xr) (rf _ dr)
    have pr := (real.2 p).mpr (fn0_function_l K cp.1)
    exact ⟨p,pr,(rd p y).mpr ⟨pr,.inl ⟨x,xr,cp,xy⟩⟩⟩
  obtain ⟨p,cp⟩ := gh_codePair_exists Z real.1 idg (rf _ dr) (rf _ cr)
  have pr := (real.2 p).mpr (fn0_function_l K cp.1)
  refine ⟨p,pr,(rd p _).mpr ⟨pr,.inr ⟨?_,rfl⟩⟩⟩
  intro pd
  obtain ⟨_,x,xr,xp⟩ := (cut p).mp pd
  exact ne (gh_codePair_inj Z idg (rf _ xr) (rf _ dr) (rf _ dr) (rf _ cr) xp cp).2

include real in
set_option maxHeartbeats 2400000 in
/-- Unlike the OD-real condensation argument, this keeps an *arbitrary
set of reals* fixed, including the truth value of any one test on it.
The ordinal selected may depend on both the set and the test. -/
theorem gh_fixed_real_condensation (th : Theta J R θ)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (all : ∀ y, La_d S y) (cr : M.MemberSubset C R)
    (ψ : Formula 1 1) (cl : ψ.FreeClosed) :
    ∃ β B, M.mem β θ ∧ Ja_d (M:=M) S β B ∧
      (∃ sB : M.mem S B, GhReadyAt (M:=M) S B sB) ∧
      ∃ cB : M.mem C B,
      (Formula.satisfies (⟨fun _ => ⟨C,cB⟩,fun _ => ⟨C,cB⟩⟩ : Env (rt_model_l B ⟨⟨C,cB⟩⟩) 1) ψ ↔
        Formula.satisfies (⟨fun _ => C,fun _ => C⟩ : Env M 1) ψ) := by
  obtain ⟨F,fn,onto⟩ := seed_surjected_by_reals Z real ar seed
  have ts := seed.transitive
  have rs : M.mem R S := by
    obtain ⟨p,pr,_,ps,_⟩ := seed
    exact ts p ps R ((pr R).mpr (.inr rfl))
  obtain ⟨H,G,g,gf,go⟩ := gh_fixed_adjoin Z real S fn onto
  obtain ⟨L,D,d,df,do'⟩ := gh_fixed_adjoin Z real C gf go
  have sl := (d S).mpr (.inl ((g S).mpr (.inr rfl)))
  have cc := (d C).mpr (.inr rfl)
  have tl : M.TransitiveSet L := by
    intro x xl y yx
    refine (d y).mpr (.inl ((g y).mpr (.inl ?_)))
    rcases (d x).mp xl with xh|rfl
    · rcases (g x).mp xh with xs|rfl
      · exact ts x xs y yx
      exact yx
    exact ts R rs y (cr y yx)
  let test : Lr_formula := ⟨1,ghReady_m .newest,ghReady_m_freeClosed _ rfl⟩
  let tag : Lr_formula := ⟨1,ψ,cl⟩
  obtain ⟨α,U,v,_,lu,ref⟩ := ZF.lr_finite_l J Z [test,tag] L
  have tu := v_transitive_l J v
  have lu' := tu L lu
  obtain ⟨B,H,tb,lb,hf,ho,move⟩ :=
    gh_hull_fix_initial_segment Z real ts fn onto tu lu' tl sl df do' (fun y _ => all y)
  have su := lu' S sl
  have sb := lb S sl
  have cu := lu' C cc
  have cb := lb C cc
  let ρ : Env M 1 := ⟨fun _ => S,fun _ => S⟩
  let η : Env (rt_model_l U ⟨⟨S,su⟩⟩) 1 := ⟨fun _ => ⟨S,su⟩,fun _ => ⟨S,su⟩⟩
  let ν : Env (rt_model_l B ⟨⟨S,sb⟩⟩) 1 := ⟨fun _ => ⟨S,sb⟩,fun _ => ⟨S,sb⟩⟩
  have ready : GhReady_d S :=
    ⟨jensen_ready_of_self Z all,all_jensen_values_of_zf Z,gh_has_basis_of_zf Z⟩
  have rr : Lr_reflect_d (M := M) (ghReady_m .newest) U := ref test (.head _)
  have inside := (rr ρ (fun _ => su)).mp ((ghReady_sat_l Z.1 ρ .newest).mpr ready)
  have localU := (sc_relative_sat_l tu _ (ghReady_m .newest) (ghReady_m_freeClosed _ rfl)
    η (ρ.push U) .newest (fun i => .bound i.succ) rfl
    (fun i => Fin.cases rfl (fun k => k.elim0) i)).mp inside
  have localB := (move S sl sb su (ghReady_m .newest) (ghReady_m_freeClosed _ rfl)).mpr localU
  have good : GhReadyAt (M:=M) S B sb := (ghReady_sat_l (rt_model_ext_l Z.1 tb _) ν .newest).mp localB
  obtain ⟨β,_,lev,_,_⟩ := gh_ready_limit Z tb sb good
  have cover := partialRealCode_of_surjection Z (fun _ => id) hf ho
  have rrC : Lr_reflect_d (M:=M) ψ U := ref tag (.tail _ (.head _))
  let ρc : Env M 1 := ⟨fun _ => C,fun _ => C⟩
  let ηc : Env (rt_model_l U ⟨⟨C,cu⟩⟩) 1 := ⟨fun _ => ⟨C,cu⟩,fun _ => ⟨C,cu⟩⟩
  have sc := sc_relative_sat_l tu _ ψ cl ηc (ρc.push U)
    .newest (fun i => .bound i.succ) rfl (fun i => Fin.cases rfl (fun k => k.elim0) i)
  exact ⟨β,B,partial_level_below_theta Z th ts lev cover,lev,⟨sb,good⟩,cb,
    (move C cc cb cu ψ cl).trans (sc.symm.trans (rrC ρc (fun _ => cu)).symm)⟩

#print axioms gh_fixed_adjoin
#print axioms gh_fixed_real_condensation

end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
