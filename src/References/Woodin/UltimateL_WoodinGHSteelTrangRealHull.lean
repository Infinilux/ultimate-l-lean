import UltimateL_WoodinGHSteelTrangParameterCarrier
import UltimateL_WoodinGHReadyRootsCofinal

/-! Steel–Trang's Lemma 12 first obtains a real-surjective transitive
witness. In our actual L(A,R), ordinal/real Skolem decoding for this
generator directly yields this conclusion for a tuple of bounded-formula
parameters. No regularity of Θ or determinacy is needed for that step.
It yields SCS reflection in the distinct case where EVERY set of reals is
SCS. A real-surjection alone does not imply this descriptive bound. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 1800000 in
/-- Real-sized witness reflection in a real-generated Jensen universe:
the four parameters of the application can be treated simultaneously, or
indeed any finite tuple fixed pointwise in the original transitive seed. -/
theorem gh_steel_trang_real_hull {w R A S : M.Domain} (real : Baire_d J w R)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S) (all : ∀ y, La_d S y)
    {n : Nat} (e : Env M n) (params : ∀ j, M.mem (e.bound j) S)
    (dflt : M.mem (e.free 0) S) (p : Formula 1 (n+1)) (cl : p.FreeClosed)
    (delta : p.IsDelta0) (hit : ∃ H, Formula.satisfies (e.push H) p) :
    ∃ H B F, M.mem H B ∧ Formula.satisfies (e.push H) p ∧ M.TransitiveSet B ∧
      M.MemberSubset S B ∧ M.IsSetFunctionFromTo J F R B ∧ M.IsSetSurjectiveOnto J F R B := by
  obtain ⟨h,hh⟩ := hit
  obtain ⟨q,qp⟩ := KP.exists_pair K S h
  obtain ⟨U,tc⟩ := ZF.tc_exists_l J Z q
  have trU := tc.1
  have sU := trU q tc.2.1 S ((qp S).mpr (.inl rfl))
  have hU := trU q tc.2.1 h ((qp h).mpr (.inr rfl))
  have subU : M.MemberSubset S U := trU S sU
  let u := e.free 0
  obtain ⟨F,fF,fO⟩ := seed_surjected_by_reals Z real ar seed
  obtain ⟨c,T,model,mem⟩ := smdl_membership_l J Z (X := U) ⟨u,subU u dflt⟩
  let native : Smem_d J c U T := ⟨model,mem⟩
  obtain ⟨C,codes⟩ := scode_exists_l J Z real.1
  obtain ⟨z,k,f,i,_sg,sz,_,_⟩ := source_compile_l J Z real.1 (.falsum : Formula 1 0)
    (by simp only [Definitional.Formula.FreeClosed])
  have cne : ∃ y, M.mem y C := ⟨z,(codes z).mpr ⟨k,f,i,sz⟩⟩
  obtain ⟨N,d,Q,inc,⟨g,gF,gO⟩,sub,el⟩ := real_elementary_hull_surj Z real seed.transitive fF fO
    model codes cne (fun y _ => all y) subU dflt ⟨F,fF,fO⟩
  obtain ⟨B,P,tB,iso,lawP⟩ := mc_collapse_l (ZF.models_kpi_l Z)
    ((selem_sigma1_sub_l J Z real.1 native sub el).extensional_l Z.1 trU)
  obtain ⟨k',V,j,memB,_,_,inv,el'⟩ := mc_smaps_l Z real.1 iso (smem_sub_l J native sub)
  have jF := el'.target_sub_l J Z.1 sub el
  have pB := iso.bijection_l K
  have fixed x (xs : M.mem x S) : M.PairMember J x x j := by
    obtain ⟨y,_,xy⟩ := pB.1.1.2.2 x (inc x xs)
    obtain rfl := mc_fixed_transitive_l (ZF.models_kpi_l Z) seed.transitive inc xs ((lawP x y).mp xy).2
    exact (inv x x).mpr xy
  have subB : M.MemberSubset S B := fun x xs => jF.1.1.input_mem_of_pairMember (fixed x xs)
  obtainₛ G,GF,read := ⟪P ∘ g⟫ via gF,pB.1.1
  have go : M.IsSetSurjectiveOnto J G R B := by
    intro y hy
    obtain ⟨v,vN,vy⟩ := pB.2 y hy
    obtain ⟨r,rR,rv⟩ := gO v vN
    exact ⟨r,rR,(read r y).mpr ⟨rR,v,rv,vy⟩⟩
  let neU : Nonempty {y // M.mem y U} := ⟨⟨u,subU u dflt⟩⟩
  let neB : Nonempty {y // M.mem y B} := ⟨⟨u,subB u dflt⟩⟩
  let η : Env (rt_model_l U neU) n :=
    ⟨fun i => ⟨e.bound i,subU _ (params i)⟩,fun _ => ⟨u,subU u dflt⟩⟩
  let ρ : Env (rt_model_l B neB) n :=
    ⟨fun i => ⟨e.bound i,subB _ (params i)⟩,fun _ => ⟨u,subB u dflt⟩⟩
  have freeEx : (show Formula 1 n from .existsE p).FreeClosed := cl
  have absU := rt_model_delta_l trU neU delta (η.push ⟨h,hU⟩)
  have bdU : (image_env_l Subtype.val (η.push ⟨h,hU⟩)).bound = (e.push h).bound := by
    funext i; exact Fin.cases rfl (fun _ => rfl) i
  have satU : Formula.satisfies η (.existsE p) := (Formula.satisfies_exists_iff ..).mpr
    ⟨⟨h,hU⟩,absU.mpr ((Formula.closed_env_l p cl bdU).mpr hh)⟩
  have move := (smem_formula_l J memB neB (.existsE p) ρ).trans
    ((smap_source_l J Z real.1 memB.1 native.1 jF (.existsE p) freeEx ⟨ρ.bound,ρ.free⟩
      ⟨η.bound,η.free⟩ (fun i => fixed _ (params i))).trans (smem_formula_l J native neU _ η).symm)
  obtain ⟨v,hv⟩ := (Formula.satisfies_exists_iff ..).mp (move.mpr satU)
  have bdB : (image_env_l Subtype.val (ρ.push v)).bound = (e.push v.val).bound := by
    funext i; exact Fin.cases rfl (fun _ => rfl) i
  exact ⟨v.val,B,G,v.property,(Formula.closed_env_l p cl bdB).mp
    ((rt_model_delta_l tB neB delta (ρ.push v)).mp hv),tB,subB,GF,go⟩

/-- Genuine carrier reflection for the all-sets-Suslin/co-Suslin case.
The extra hypothesis is on the pointclass, not on witnesses, carriers,
Sigma-one correctness, or correctness of an arbitrary oracle. -/
theorem gh_steel_trang_reflection_of_all_scs {w R A S x f g : M.Domain}
    (real : Baire_d J w R) (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (all : ∀ y, La_d S y) (xr : M.mem x R) (idx : Kc_index_d J w f g)
    (every : ∀ b, M.MemberSubset b R → GhTwoSuslin Z w R b) : GhSCSCarrierReflection Z w R x f g := by
  let env : Env M 4 := ⟨fun j => [R,x,f,g].get j,fun _ => R⟩
  intro p cl dl hit
  obtain ⟨s,hp,tc⟩ := seed
  have rS := tc.1 s tc.2.1 R ((hp R).mpr (.inr rfl))
  have re := tc.1 R rS
  have fs := re f ((real.2 _).mpr (fn0_function_l K idx.fst))
  have gs := re g ((real.2 _).mpr (fn0_function_l K idx.snd))
  have se : Seed (M:=M) A R S := ⟨s,hp,tc⟩
  have par : ∀ i, M.mem (env.bound i) S :=
    Fin.cases rS (Fin.cases (re x xr) (Fin.cases fs (Fin.cases gs (fun j => j.elim0))))
  obtain ⟨H,T,F,ht,hp',tr,_,fn,onto⟩ := gh_steel_trang_real_hull Z real ar se all env par rS p cl dl hit
  obtain ⟨B,P,br,_,read,edges,wc⟩ := gh_forward_code Z real idx tr fn onto
  exact ⟨H,T,P,F,B,hp',ht,wc,edges,read,every B br⟩

/-- Restricted Steel–Trang input: seek a new SCS witness for the
single fixed real-language test. No arbitrary set of reals is a parameter.
The successful witness need not agree pointwise with the original one. -/
def GhMarkedSCSBasis (w R x f g : M.Domain) : Prop :=
  (∃ E, M.MemberSubset E R ∧ GhFixedGoal (M:=M) x f g E R) →
    ∃ E, GhFixedGoal (M:=M) x f g E R ∧ GhTwoSuslin Z w R E

/-- If all real sets are SCS the original marked witness itself works;
no reflection, Skolemization, or Martin conversion is needed for this part. -/
theorem gh_marked_scs_basis_of_all {w R x f g : M.Domain}
    (every : ∀ b, M.MemberSubset b R → GhTwoSuslin Z w R b) :
    GhMarkedSCSBasis Z w R x f g := by
  rintro ⟨E,er,ok⟩
  exact ⟨E,ok,every E er⟩

/-- Apply the weaker fixed-test reflection directly in the same relative
model as the original witness, then contradict the actual failed decoder. -/
theorem gh_separation_of_marked_scs_martin
    (basis : GhTraced fun {L} B R => ∀ w x f g,
      Baire_d (kp_pair_l (ZF.modelsKP B)) w R → L.mem x R →
      Kc_index_d (kp_pair_l (ZF.modelsKP B)) w f g → GhMarkedSCSBasis B w R x f g)
    (martin : GhForRelative fun B R => ∀ w θ,
      Baire_d (kp_pair_l (ZF.modelsKP B)) w R → AD_d (kp_pair_l (ZF.modelsKP B)) →
      Dc_d (kp_pair_l (ZF.modelsKP B)) w → Theta (kp_pair_l (ZF.modelsKP B)) R θ →
      ∀ E, GhTwoSuslin B w R E → GhPresented B w R θ E) :
    Derives ultimateZFC (negative traceSentence) := by
  apply gh_separation_of_no_unpresented_tests
  rintro ⟨V,C,cnt,tr,u,w,R,Γ,A,S,real,top,ag,t,d,k,_,_,_,v,r,P,low,read,_,ne,up,θ,th,all⟩
  let D := ZFC.models_zf_l C
  let Z := la_model_zf_l S D t.transitive
  let L := relativeModel D S
  let U := t.real D
  let HZ := ZFC.models_zf_l (hod_zfc Z)
  obtain ⟨sub,ub⟩ := (top A).mp ag
  obtain ⟨x,xp⟩ := ne
  obtain ⟨f,g,idx⟩ := kc_index_exists_l (ZFC.models_zf_l k) low.1
  have lower := cut_baire_up HZ d (ZFC.models_zf_l k) low
  let i := ghHodIncl Z
  let inc : FullMap (d.model HZ) (hod_model_l Z) := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    rank_inclusion (v_transitive_l _ d.rank) d.ne⟩
  have mid := idx.image_l (ZFC.models_zf_l k) HZ inc.map inc.inj inc.full low.1
  have high := mid.image_l HZ Z i.map i.inj i.full lower.1
  have xr : L.mem x.val.val U := real_image Z i.inj i.full HZ lower up (x:=x.val) ((read x).mp xp).1
  have ad := gh_trace_ad V C cnt u.woodins tr real sub ub t
  have dc := gh_relative_dc C real sub t _ up.1
  obtain ⟨start,miss⟩ := all x xp f g idx
  obtain ⟨E,pass,trees⟩ := basis V C cnt u.woodins tr real sub ub t _ _ _ _ up xr high start
  exact miss decode decode_closed E pass (martin V C cnt u.woodins real sub ub t _ θ up ad dc th E trees)

#print axioms gh_marked_scs_basis_of_all
#print axioms gh_separation_of_marked_scs_martin

#print axioms gh_steel_trang_real_hull
#print axioms gh_steel_trang_reflection_of_all_scs
end UltimateL.Intro.RankMarker
