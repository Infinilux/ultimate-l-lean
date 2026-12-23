import UltimateL_WoodinGHTreeFiber
import UltimateL_WoodinGHVoteChartedBoundary
import UltimateL_WoodinGHFiniteModulus
import UltimateL_SteelForcingLift
import UltimateL_WoodinGHPathPair
import YesMetaZFC.SetTheory.Ord.FirstCrossing

/-! Martin--Steel, Theorem 1.1: the complement of the good strategy codes
A* is genuinely Suslin.  A branch over a code retains the INPUT real and
the original ordinal witness, in that order, with no extra output real
inserted among the witness letters. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w I e : M.Domain} (hw : M.IsOmega w) (idx : Fseq_space_d J w w I)
    (num : M.IsSetFunctionFromTo J e I w)

set_predicate GhMSAddress / ghMSAddress_m (w e x i j) in M :=
  ⟪∃ l ∈ w, Formula.satisfies_isSuccessor_iff(l,i) ∧
    ∃ r, Fn0_d(l,w,r) ∧ r ⊆ x ∧ rd_entry0_sat_l(r,j,e)⟫

/-- The answer at i is the strategy digit addressed by the input
prefix through i, exactly as in the Martin--Steel code convention. -/
set_predicate GhMSEval / ghMSEval_m (w e σ x y) in M :=
  ⟪∀ i ∈ w, ∀ j a, GhMSAddress(w,e,x,i,j) → rd_entry0_sat_l(j,a,σ) → rd_entry0_sat_l(i,a,y)⟫

include Z hw idx num in
private theorem ms_addresses {x : M.Domain} (xf : Fn0_d w w x) :
    ∃ L, M.IsSetFunctionFromTo J L w w ∧
      ∀ i j, Rd_entry_d i j L ↔ M.mem i w ∧ GhMSAddress (M:=M) w e x i j := by
  obtainₛ (point) L,lf,law := ⟪i ∈ w ↦ j ∈ w | GhMSAddress(w,e,x,i,j)⟫ using J
  case value =>
    intro i iw
    obtain ⟨l,sl,lw⟩ := hw.1.2 i iw
    obtain ⟨r,rf,cut,_⟩ := ds_prefix_l J Z hw (fn0_function_l K xf) lw
    obtain ⟨j,jw,rj⟩ := num.2.2 r ((idx r).mpr ⟨l,lw,rf⟩)
    refine ⟨j,jw,⟨l,lw,sl,r,fn0_of_function_l K rf,
      (ds_restrict_iff_l J rf (fn0_function_l K xf).1).mp cut,rj⟩,?_⟩
    rintro j' ⟨l',_,sl',r',rf',rx',rj'⟩
    obtain rfl := sl.eq Z.1 sl'
    obtain rfl := cut.eq Z.1 ((ds_restrict_iff_l J (fn0_function_l K rf') (fn0_function_l K xf).1).mpr rx')
    exact num.1.2 _ _ _ rj rj'
  exact ⟨L,lf,law⟩

include Z hw idx num in
theorem gh_martin_eval_exists {σ x : M.Domain} (sf : Fn0_d w w σ) (xf : Fn0_d w w x) :
    ∃ y, Fn0_d w w y ∧ GhMSEval (M:=M) w e σ x y := by
  obtain ⟨L,lf,law⟩ := ms_addresses Z hw idx num xf
  obtainₛ (point) y,yf,read := ⟪i ∈ w ↦ a ∈ w |
    ∃ j, rd_entry0_sat_l(i,j,L) ∧ rd_entry0_sat_l(j,a,σ)⟫ using J
  case value =>
    intro i iw
    obtain ⟨j,jw,ij⟩ := lf.2.2 i iw
    obtain ⟨a,aw,ja⟩ := sf.2.1 j jw
    refine ⟨a,aw,⟨j,ij,ja⟩,?_⟩
    rintro b ⟨j',ij',jb⟩
    obtain rfl := lf.1.2 _ _ _ ij' ij
    exact (fn0_function_l K sf).1.2 _ _ _ ja jb
  exact ⟨y,fn0_of_function_l K yf,fun i iw j a addr ja =>
    (read i a).mpr ⟨iw,j,(law i j).mpr ⟨iw,addr⟩,ja⟩⟩

include Z in
private theorem ms_subword {i m P s x y : M.Domain} (sf : Fn0_d i P s)
    (sx : M.MemberSubset s x) (im : M.MemberSubset i m) (agree : GhAgree m x y) :
    M.MemberSubset s y := by
  intro d ds
  obtain ⟨j,ji,b,_,db⟩ := sf.1 d ds
  obtain ⟨d',d'b,dy⟩ := (agree j (im j ji) b).mp ⟨d,db,sx d ds⟩
  exact kpair_unique_l M Z.1 d'b db ▸ dy

include Z hw idx num in
theorem gh_martin_eval_finite_read {σ x y : M.Domain}
    (sf : Fn0_d w w σ) (xf : Fn0_d w w x) (yf : Fn0_d w w y)
    (eval : GhMSEval (M:=M) w e σ x y) {n : M.Domain} (nw : M.mem n w) :
    ∃ m, M.mem m w ∧ M.MemberSubset n m ∧ ∀ σ' x' y', Fn0_d w w y' →
      GhAgree m σ σ' → GhAgree m x x' → GhMSEval (M:=M) w e σ' x' y' → GhAgree n y y' := by
  obtain ⟨L,lf,read⟩ := ms_addresses Z hw idx num xf
  obtain ⟨k,kw,bound⟩ := ZF.omega_prefix_bound_l Z hw lf nw
  obtain ⟨m,mw,nm,km⟩ := gh_max_nat Z (hw.isOrdinal K) nw kw
  refine ⟨m,mw,nm,?_⟩
  intro σ' x' y' yf' ss xx ev' i in' a
  have iw := (hw.isOrdinal K).transitive n nw i in'
  obtain ⟨j,jw,ij⟩ := lf.2.2 i iw
  obtain ⟨_,l,lw,sl,t,tf,tx,tj⟩ := (read i j).mp ij
  have lm : M.MemberSubset l m := by
    intro b bl
    rcases (sl b).mp bl with bi|eq
    · exact nm _ (((hw.isOrdinal K).mem nw).transitive i in' b bi)
    · exact nm _ ((Z.1.eq_of_same_members b i eq) ▸ in')
  have addr' : GhMSAddress (M:=M) w e x' i j :=
    ⟨l,lw,sl,t,tf,ms_subword Z tf tx lm xx,tj⟩
  obtain ⟨b,_,jb⟩ := sf.2.1 j jw
  have ib := eval i iw j b ((read i j).mp ij).2 jb
  have ib' := ev' i iw j b addr' ((ss j (km j (bound i j (.inl in') ij)) b).mp jb)
  exact ⟨fun ia => (fn0_function_l K yf).1.2 _ _ _ ib ia ▸ ib',
    fun ia => (fn0_function_l K yf').1.2 _ _ _ ib' ia ▸ ib⟩


set_predicate GhMSStarBad / ghMSStarBad_m (w P Q A e T b) in M :=
  ⟪∃ σ x y f h, Fn0_d(w,w,σ) ∧ Fn0_d(w,w,x) ∧ Fn0_d(w,w,y) ∧
    Fn0_d(w,P,f) ∧ Fn0_d(w,Q,h) ∧ Fn0_d(w,A,b) ∧
    Td_zip_d(x,f,h) ∧ Td_zip_d(σ,h,b) ∧ GhMSEval(w,e,σ,x,y) ∧ GhPlayBranch(w,P,Q,T,y,f)⟫

variable {P Q T A H : M.Domain} (pair : M.IsCartesianProduct J Q w P)
    (prod : M.IsCartesianProduct J A w Q) (fs : Fseq_space_d J w A H)

include Z in
private theorem ms_same_prefix {w P m r b c : M.Domain} (rf : Fn0_d m P r)
    (bf : Fn0_d w P b) (cf : Fn0_d w P c) (rb : M.MemberSubset r b)
    (rc : M.MemberSubset r c) : GhAgree m b c := by
  intro i im a
  have one {b} (bf : Fn0_d w P b) (rb : M.MemberSubset r b) :=
    ((ds_restrict_iff_l J (fn0_function_l K rf) (fn0_function_l K bf).1).mpr rb).2 i a
  exact ((one bf rb).trans (and_iff_right im)).symm.trans ((one cf rc).trans (and_iff_right im))

include Z hw idx num fs in
set_option maxHeartbeats 1600000 in
/-- The actual counterexample tree on strategy digits and pairs (input
digit, original ordinal). Over each prescribed pair sequence, being
a branch is equivalent to the original tree accepting the evaluated
output along the prescribed ordinal sequence. -/
theorem gh_martin_star_complement_tree (T : M.Domain) :
    ∃ U, Tree_d H U ∧ ∀ σ x y f h b,
      Fn0_d w w σ → Fn0_d w w x → Fn0_d w w y → Fn0_d w P f →
      Fn0_d w Q h → Fn0_d w A b → Td_zip_d x f h → Td_zip_d σ h b →
      GhMSEval (M:=M) w e σ x y →
      (Branch_d H U b ↔ GhPlayBranch (M:=M) w P Q T y f) := by
  obtainₛ U,read := ⟪r ∈ H | ∃ b, r ⊆ b ∧ GhMSStarBad(w,P,Q,A,e,T,b)⟫
  refine ⟨U,⟨fun r ru => ((read r).mp ru).1,?_⟩,?_⟩
  · intro r ru t th tr
    obtain ⟨_,b,rb,bad⟩ := (read r).mp ru
    exact (read t).mpr ⟨th,b,(fun d h => rb d (tr d h)),bad⟩
  intro σ x y f h b sf xf yf ff hf bf xfh shb ev
  constructor
  · intro br
    refine ⟨yf,ff,?_⟩
    intro n nw t v tf ty vf vF
    obtain ⟨m,mw,nm,look⟩ := gh_martin_eval_finite_read Z hw idx num sf xf yf ev nw
    obtain ⟨r,rf,cut,_⟩ := ds_prefix_l J Z hw (fn0_function_l K bf) mw
    have rb := (ds_restrict_iff_l J rf (fn0_function_l K bf).1).mp cut
    obtain ⟨_,b',rb',σ',x',y',f',h',sf',xf',yf',ff',hf',bf',xfh',shb',ev',bad⟩ :=
      (read r).mp (br r ((fs r).mpr ⟨m,mw,rf⟩) rb)
    have close := ms_same_prefix Z (fn0_of_function_l K rf) bf bf' rb rb'
    obtain ⟨ss,hh⟩ := gh_path_unpair Z sf hf shb sf' hf' shb' close
    obtain ⟨xx,hh'⟩ := gh_path_unpair Z xf ff xfh xf' ff' xfh' hh
    have yy := look σ' x' y' yf' ss xx ev'
    have ty' := ms_subword Z tf ty (fun _ => id) yy
    have vf' := ms_subword Z vf vF nm hh'
    exact bad.2.2 n nw t v tf ty' vf vf'
  · intro bad r rh rb
    exact (read r).mpr ⟨rh,b,rb,σ,x,y,f,h,sf,xf,yf,ff,hf,bf,xfh,shb,ev,bad⟩

open UltimateL.Sealing.Reduction
include Z hw idx num pair prod fs in
theorem gh_martin_star_projects (T : M.Domain) :
    ∃ U, Tree_d H U ∧ ∀ σ, Fn0_d w w σ →
      (Tp_projection_d J w w A H U σ ↔
        ∃ x y f, Fn0_d w w x ∧ Fn0_d w w y ∧ GhMSEval (M:=M) w e σ x y ∧
          GhPlayBranch (M:=M) w P Q T y f) := by
  obtain ⟨U,tree,rd⟩ := gh_martin_star_complement_tree Z hw idx num (P:=P) (Q:=Q) fs T
  refine ⟨U,tree,?_⟩
  intro σ sf
  constructor
  · intro hit
    obtain ⟨h,b,hf,bf,zip,br⟩ := (tp_zip_branch_l Z prod sf).mp hit
    obtain ⟨x,f,xf,ff,xfh⟩ := gh_unpack Z pair hf
    obtain ⟨y,yf,ev⟩ := gh_martin_eval_exists Z hw idx num sf xf
    exact ⟨x,y,f,xf,yf,ev,(rd σ x y f h b sf xf yf ff hf bf xfh zip ev).mp br⟩
  · rintro ⟨x,y,f,xf,yf,ev,bad⟩
    obtain ⟨h,hf,xfh⟩ := td_zip_exists_l Z pair xf bad.2.1
    obtain ⟨b,bf,zip⟩ := td_zip_exists_l Z prod sf hf
    exact (tp_zip_branch_l Z prod sf).mpr
      ⟨h,b,hf,bf,zip,(rd σ x y f h b sf xf yf bad.2.1 hf bf xfh zip ev).mpr bad⟩

/-- The set of all codes whose Lipschitz maps take every input into E.
No scale, determinacy, measurability or uniformization is built into it. -/
set_predicate GhMSGood / ghMSGood_m (w R e E σ) in M :=
  ⟪∀ x ∈ R, ∀ y ∈ R, GhMSEval(w,e,σ,x,y) → y ∈ E⟫

open UltimateL.Intro.Remark44.Bounded
include Z idx num in
set_option maxHeartbeats 1400000 in
theorem gh_martin_star_actual_cosuslin {R θ E B P : M.Domain} (real : Baire_d J w R)
    (th : Theta J R θ) (pt : M.mem P θ) (dual : GhOrdinaryProjection Z w P B)
    (neg : ∀ y, M.mem y B ↔ M.mem y R ∧ ¬ M.mem y E) :
    ∃ D ρ, M.mem ρ θ ∧ GhOrdinaryProjection Z w ρ D ∧
      ∀ σ, M.mem σ D ↔ M.mem σ R ∧ ¬ GhMSGood (M:=M) w R e E σ := by
  obtain ⟨Q,F,T,pair,space,_,pr⟩ := dual
  obtainₛ A,prod := ⟪w × Q⟫ using J
  obtain ⟨H,fs⟩ := ZF.fseq_space_exists_l J Z real.1 A
  obtain ⟨U,tree,rd⟩ := gh_martin_star_projects Z real.1 idx num pair prod fs T
  obtain ⟨ρ,j,rt,_,inj⟩ := gh_packed_letters Z pair real th pt
  obtainₛ A',prod' := ⟪w × ρ⟫ using J
  obtain ⟨H',fs'⟩ := ZF.fseq_space_exists_l J Z real.1 A'
  obtain ⟨_,cj⟩ := exists_coord_inj Z prod prod' inj
  obtain ⟨U',tree',_,same⟩ := recode_tree_of_inj Z real.1 cj fs fs' tree
  obtainₛ D,read := ⟪σ ∈ R | ¬ GhMSGood(w,R,e,E,σ)⟫
  refine ⟨D,ρ,rt,⟨A',H',U',prod',fs',tree',?_⟩,read⟩
  intro σ sf
  have sr := (real.2 σ).mpr (fn0_function_l K sf)
  refine (same σ).trans ((rd σ sf).trans (Iff.trans ?_ ((read σ).trans (and_iff_right sr)).symm))
  constructor
  · rintro ⟨x,y,f,xf,yf,ev,bad⟩ good
    exact ((neg y).mp ((pr y yf).mp (gh_play_projects_real Z real.1 pair space bad))).2
      (good x ((real.2 x).mpr (fn0_function_l K xf)) y ((real.2 y).mpr (fn0_function_l K yf)) ev)
  · intro notGood
    have fail : ∃ x, M.mem x R ∧ ∃ y, M.mem y R ∧ GhMSEval (M:=M) w e σ x y ∧ ¬ M.mem y E :=
      Classical.byContradiction fun none => notGood (fun x xr y yr ev =>
        Classical.byContradiction fun no => none ⟨x,xr,y,yr,ev,no⟩)
    obtain ⟨x,xr,y,yr,ev,no⟩ := fail
    have yf := fn0_of_function_l K ((real.2 y).mp yr)
    obtain ⟨f,bad⟩ := gh_play_branch Z pair space yf ((pr y yf).mpr ((neg y).mpr ⟨yr,no⟩))
    exact ⟨x,y,f,fn0_of_function_l K ((real.2 x).mp xr),yf,ev,bad⟩


include Z hw idx num in
/-- No extra input lookahead: with the code fixed, the map in the input
real is genuinely Lipschitz in the paper's metric convention. -/
theorem gh_martin_eval_nonexpansive {σ x x' y y' n : M.Domain}
    (sf : Fn0_d w w σ) (xf : Fn0_d w w x) (yf : Fn0_d w w y) (yf' : Fn0_d w w y')
    (ev : GhMSEval (M:=M) w e σ x y) (ev' : GhMSEval (M:=M) w e σ x' y')
    (nw : M.mem n w) (agree : GhAgree n x x') : GhAgree n y y' := by
  obtain ⟨L,lf,read⟩ := ms_addresses Z hw idx num xf
  intro i ii d
  have iw := (hw.isOrdinal K).transitive n nw i ii
  obtain ⟨j,jw,ij⟩ := lf.2.2 i iw
  obtain ⟨_,l,lw,sl,r,rf,rx,rj⟩ := (read i j).mp ij
  have ln : M.MemberSubset l n := by
    intro c cl
    rcases (sl c).mp cl with ci|eq
    · exact ((hw.isOrdinal K).mem nw).transitive i ii c ci
    · exact (Z.1.eq_of_same_members c i eq) ▸ ii
  obtain ⟨b,_,jb⟩ := sf.2.1 j jw
  have ib := ev i iw j b ((read i j).mp ij).2 jb
  have ib' := ev' i iw j b ⟨l,lw,sl,r,rf,ms_subword Z rf rx ln agree,rj⟩ jb
  exact ⟨fun id' => (fn0_function_l K yf).1.2 _ _ _ ib id' ▸ ib',
    fun id' => (fn0_function_l K yf').1.2 _ _ _ ib' id' ▸ ib⟩

include Z in
theorem gh_martin_build_star_from_dual {R θ E B P : M.Domain} (real : Baire_d J w R)
    (th : Theta J R θ) (pt : M.mem P θ) (dual : GhOrdinaryProjection Z w P B)
    (neg : ∀ y, M.mem y B ↔ M.mem y R ∧ ¬ M.mem y E) :
    ∃ I e D ρ, Fseq_space_d J w w I ∧ M.IsSetInjectionFromTo J e I w ∧
      M.mem ρ θ ∧ GhOrdinaryProjection Z w ρ D ∧
      ∀ σ, M.mem σ D ↔ M.mem σ R ∧ ¬ GhMSGood (M:=M) w R e E σ := by
  obtain ⟨I,idx⟩ := ZF.fseq_space_exists_l J Z real.1 w
  obtain ⟨idw,hi,_⟩ := ZF.exists_identityBijection Z J w
  obtain ⟨e,inj⟩ := ZF.countable_fseq_l J Z real.1 ⟨idw,hi⟩ idx
  obtain ⟨D,ρ,rt,tree,read⟩ := gh_martin_star_actual_cosuslin Z idx inj.1 real th pt dual neg
  exact ⟨I,e,D,ρ,idx,inj,rt,tree,read⟩

#print axioms gh_martin_eval_nonexpansive
#print axioms gh_martin_build_star_from_dual
#print axioms gh_martin_eval_exists
#print axioms gh_martin_eval_finite_read
#print axioms gh_martin_star_complement_tree
#print axioms gh_martin_star_projects
#print axioms gh_martin_star_actual_cosuslin
end UltimateL.Intro.RankMarker
