import ColumnFixedHCRealHull
import UltimateL_WoodinGHBoundedNativeImage
import UltimateL_WoodinGHHullChain
import YesMetaZFC.SetTheory.Pmax.Parameter.HCFormulaTruth

namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2400000

include Z in
/-- Reflect the one genuine Jensen readiness test inside the actual
relative inner universe. The resulting transitive carrier is read in
the ambient universe with the same seed and object. -/
theorem relative_ready_carrier {S a : M.Domain} (tr : M.TransitiveSet S) (ha : La_d S a) :
    ∃ U, M.TransitiveSet U ∧ M.mem a U ∧ ∃ su : M.mem S U, GhReadyAt (M:=M) S U su := by
  let L := relativeModel Z S
  let W := la_model_zf_l S Z tr
  let k := ZF.modelsKP W
  let I := kp_pair_l k
  let e : FullMap L M := ⟨Subtype.val,(la_inner_l Z tr).inj,(la_inner_l Z tr).full⟩
  let s : L.Domain := ⟨S,la_seed_l S (ZF.models_kpi_l Z)⟩
  let x : L.Domain := ⟨a,ha⟩
  have all : ∀ y : L.Domain, La_d s y := la_model_all_l Z tr
  have ready : GhReady_d (M:=L) s := ⟨jensen_ready_of_self W all,all_jensen_values_of_zf W,gh_has_basis_of_zf W⟩
  obtain ⟨D,pair⟩ := KP.exists_pair k s x
  let test : Lr_formula := ⟨1,ghReady_m .newest,ghReady_m_freeClosed _ rfl⟩
  obtain ⟨α,U,v,_,du,ref⟩ := ZF.lr_finite_l I W [test] D
  have tu := v_transitive_l I v
  have su := tu D du s ((pair s).mpr (.inl rfl))
  have xu := tu D du x ((pair x).mpr (.inr rfl))
  let ρ : Env L 1 := ⟨fun _ => s,fun _ => s⟩
  let η : Env (rt_model_l U ⟨⟨s,su⟩⟩) 1 := ⟨fun _ => ⟨s,su⟩,fun _ => ⟨s,su⟩⟩
  have rr : Lr_reflect_d (M:=L) (ghReady_m .newest) U := ref test (.head _)
  have inside := (rr ρ (fun _ => su)).mp ((ghReady_sat_l W.1 ρ .newest).mpr ready)
  have loc := (sc_relative_sat_l tu _ (ghReady_m .newest) (ghReady_m_freeClosed _ rfl)
    η (ρ.push U) .newest (fun i => .bound i.succ) rfl (fun i => Fin.cases rfl (fun j => j.elim0) i)).mp inside
  have ok : GhReadyAt (M:=L) s U su := (ghReady_sat_l (rt_model_ext_l W.1 tu _) η .newest).mp loc
  exact ⟨e.map U,image_transitive_l e.map e.full tu,e.mem.mpr xu,e.mem.mpr su,
    gh_ready_at_full_image Z W e tu su ok⟩

/-- HC constructibility has countable, genuine Ready witnesses. In
particular no satisfaction predicate for the full proper class is
needed when deciding membership of an HC object in a real-generated
constructible model. -/
theorem hc_constructible_ready_iff {w S a : M.Domain} (hw : M.IsOmega w) (dc : Dc_d J w)
    (tr : M.TransitiveSet S) (shc : Kh_counted_d w S) (ahc : Kh_counted_d w a) :
    La_d S a ↔ ∃ B, Kh_counted_d w B ∧ M.TransitiveSet B ∧ M.mem a B ∧
      ∃ sb : M.mem S B, GhReadyAt (M:=M) S B sb := by
  constructor
  · intro ha
    obtain ⟨U,ut,au,su,ready⟩ := relative_ready_carrier Z tr ha
    obtain ⟨X,h,xt,sx,hf,hi⟩ := shc
    obtain ⟨Y,k,yt,ay,kf,ki⟩ := ahc
    obtain ⟨C,cu⟩ := KP.exists_unionOfTwo K X Y
    have ct : M.TransitiveSet C := fun p pc q qp =>
      (cu q).mpr (((cu p).mp pc).imp (fun px=>xt p px q qp) (fun py=>yt p py q qp))
    have cc := ZF.countable_union_two_l J Z hw
      ⟨h,fn0_function_l K hf,fun x y i xi yi=>hi x (hf.bound_l xi).1 y (hf.bound_l yi).1 i (hf.bound_l xi).2 xi yi⟩
      ⟨k,fn0_function_l K kf,fun x y i xi yi=>ki x (kf.bound_l xi).1 y (kf.bound_l yi).1 i (kf.bound_l xi).2 xi yi⟩ cu
    obtain ⟨L,ll⟩ := KP.intersection_exists_d K C U
    have lt : M.TransitiveSet L := fun p pl q qp =>
      (ll q).mpr ⟨ct p ((ll p).mp pl).1 q qp,ut p ((ll p).mp pl).2 q qp⟩
    have sub : M.MemberSubset L U := fun p hp=>((ll p).mp hp).2
    have sl : M.mem S L := (ll S).mpr ⟨(cu S).mpr (.inl sx),su⟩
    have al : M.mem a L := (ll a).mpr ⟨(cu a).mpr (.inr ay),au⟩
    obtain ⟨i,hij⟩ := ZF.exists_inclusionInjection Z J (fun p hp=>((ll p).mp hp).1)
    obtain ⟨j,jj⟩ := cc
    have lc := ZF.exists_compositionInjection Z J hij jj
    obtain ⟨c,R,model,mem⟩ := smdl_membership_l J Z (X:=U) ⟨S,su⟩
    let native : Smem_d J c U R := ⟨model,mem⟩
    obtain ⟨N,d,Q,submodel,inc,nc,el⟩ :=
      gh_countable_elementary Z hw dc model ⟨S,sl⟩ sub lc
    obtain ⟨B,P,tB,iso,law⟩ := mc_collapse_l (ZF.models_kpi_l Z)
      ((selem_sigma1_sub_l J Z hw native submodel el).extensional_l Z.1 ut)
    obtain ⟨b,V,j,memB,_,_,inv,el'⟩ := mc_smaps_l Z hw iso (smem_sub_l J native submodel)
    have jF := el'.target_sub_l J Z.1 submodel el
    have pB := iso.bijection_l K
    have fixed x (xl : M.mem x L) : M.PairMember J x x j := by
      obtain ⟨y,_,xy⟩ := pB.1.1.2.2 x (inc x xl)
      have eq := mc_fixed_transitive_l (ZF.models_kpi_l Z) lt inc xl ((law x y).mp xy).2
      subst y
      exact (inv x x).mpr xy
    have sb := jF.1.1.input_mem_of_pairMember (fixed S sl)
    have ab := jF.1.1.input_mem_of_pairMember (fixed a al)
    let η : Env (rt_model_l U ⟨⟨S,su⟩⟩) 1 := ⟨fun _=>⟨S,su⟩,fun _=>⟨S,su⟩⟩
    let ρ : Env (rt_model_l B ⟨⟨S,sb⟩⟩) 1 := ⟨fun _=>⟨S,sb⟩,fun _=>⟨S,sb⟩⟩
    let ψ := ghReady_m (.newest : Term 1)
    have ψc := ghReady_m_freeClosed (.newest : Term 1) rfl
    have eq := (smem_formula_l J memB _ ψ ρ).trans
      ((smap_source_l J Z hw memB.1 native.1 jF ψ ψc
        ⟨ρ.bound,ρ.free⟩ ⟨η.bound,η.free⟩ (fun _=>fixed S sl)).trans (smem_formula_l J native _ ψ η).symm)
    have rb : GhReadyAt (M:=M) S B sb := (ghReady_sat_l (rt_model_ext_l Z.1 tB _) ρ .newest).mp
      (eq.mpr ((ghReady_sat_l (rt_model_ext_l Z.1 ut _) η .newest).mpr ready))
    obtain ⟨h,hb⟩ := nc
    obtain ⟨r,rf,_⟩ := ZF.exists_inverseBijection Z J pB
    obtain ⟨G,g⟩ := ZF.exists_compositionInjection Z J rf hb
    obtain ⟨T,tt⟩ := KP.exists_insert K B B
    have trT : M.TransitiveSet T := fun x xt y yx =>
      (tt y).mpr (.inl (((tt x).mp xt).elim (fun xb=>tB x xb y yx) (fun e=>e ▸ yx)))
    obtain ⟨F,ff⟩ := ZF.countable_insert_l J Z hw ⟨G,g⟩ tt
    exact ⟨B,⟨T,F,trT,(tt B).mpr (.inr rfl),fn0_of_function_l K ff.1,
      fun x _ y _ i _ xi yi=>ff.2 x y i xi yi⟩,tB,ab,sb,rb⟩
  · rintro ⟨B,_,bt,ab,sb,rd⟩
    obtain ⟨β,_,lev,_,_⟩ := gh_ready_limit Z bt sb rd
    exact ⟨β,B,lev,ab⟩

#print axioms relative_ready_carrier
#print axioms hc_constructible_ready_iff
end UltimateL.RouteUniform
