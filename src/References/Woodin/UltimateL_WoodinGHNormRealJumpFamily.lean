import UltimateL_WoodinGHNormRealJump
import UltimateL_WoodinGHNormFamilyEscape
import UltimateL_WoodinGHNormRudWadge
import UltimateL_WoodinGHPairMap

/-! A single real set in the genuine upper level whose sections are
exactly the old real sets. Every old set continuously reduces to it;
it is strictly above each old signed degree by the literal diagonal.
No tree for this family is postulated or deduced here. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 1700000

include Z in
private theorem level_sep {S α V A : M.Domain} (ss : M.TransitiveSet S)
    (stage : Ja_d S α V) (nz : ∃j,M.mem j α) (av : M.mem A V) {n}
    (φ : Delta0UnarySchema n) (ρ : Env M n) (params : ∀i,M.mem (ρ.bound i) V) :
    ∃Y,M.mem Y V ∧ ∀x,M.mem x Y ↔ M.mem x A ∧ φ.toUnarySchema.denote ρ x := by
  rcases js_ordinal_cases_l Z.1 stage.1 with zero|⟨a,aa,s⟩|lim
  · obtain ⟨j,ja⟩ := nz
    exact (zero j ja).elim
  · obtain ⟨C,jc⟩ := ja_value_exists_l S K₁ a
    exact gh_norm_successor_separation Z (ja_transitive_l S K₁ ss jc)
      (ja_successor_l S K₁ (stage.1.mem aa) s jc stage.2) av φ ρ params
  · exact plain_jensen_limit_separation Z lim ss stage av φ ρ params

include Z in
theorem gh_norm_row_continuous {w R f g B r Y : M.Domain} (real : Baire_d J w R)
    (idx : Kc_index_d J w f g) (rr : M.mem r R) (row : GhNormFamilyRow (M:=M) w R f g B r Y) :
    Reduces (M:=M) w R Y B := by
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  obtainₛ (point) h,fn,law := ⟪x ∈ R ↦ y ∈ R | y∈R ∧ GhCodePair(w,f,g,r,x,y)⟫ using J
  case total =>
    intro x xr
    obtain ⟨y,pc⟩ := gh_codePair_exists Z real.1 idx (rf r rr) (rf x xr)
    exact ⟨y,(real.2 y).mpr (fn0_function_l K pc.1),pc⟩
  case unique =>
    intro x xr y z a b
    exact gh_pair_unique Z idx (rf r rr) (rf x xr) a.2 b.2
  have pair a b (ab : Rd_entry_d a b h) := ((law a b).mp ab).2.2
  refine ⟨h,⟨fn0_of_function_l K fn,?_⟩,?_⟩
  · intro x xr y _ xy i iw
    obtain ⟨n,sn,nw⟩ := real.1.1.2 i iw
    refine ⟨n,nw,?_⟩
    intro u _ v _ uv near j ij
    obtain ⟨c,cw,ic⟩ := (rf r rr).2.1 i iw
    obtain ⟨a,aw,ia⟩ := (rf x xr).2.1 i iw
    have a' := near i sn.predecessor_mem a ia
    obtain ⟨k,kw,ik⟩ := (pair u v uv).1.2.1 i iw
    have l := (idx.read j c a).mp ((pair x y xy).2 i iw c cw a aw j ((pair x y xy).1.bound_l ij).2 ic ia ij)
    have m := (idx.read k c a).mp ((pair u v uv).2 i iw c cw a aw k kw ic a' ik)
    exact oc_pair_unique_l J Z m.2.2 l.2.2 ▸ ik
  · intro x xr y _ xy
    refine (row.2 x xr).trans ⟨?_,fun yb=>⟨y,yb,pair x y xy⟩⟩
    rintro ⟨c,cb,rc⟩
    exact gh_pair_unique Z idx (rf r rr) (rf x xr) rc (pair x y xy) ▸ cb

private set_predicate JumpCut / jumpCut_m (w R f g P G c) in M :=
  ⟪∃ r ∈ R, ∃ x ∈ R, ∃ Y ∈ P, GhCodePair(w,f,g,r,x,c) ∧ rd_entry0_sat_l(r,Y,G) ∧ x ∈ Y⟫
private set_predicate JumpDiag / jumpDiag_m (w f g B r) in M :=
  ⟪¬ ∃ c∈B,GhCodePair(w,f,g,r,r,c)⟫

theorem gh_norm_real_jump_family {w R f g I S α V U P G : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (words : Fseq_space_d J w w I)
    (ss : M.TransitiveSet S) (stage : Ja_d S α V) (step : Jh_step_d V U) (nz : ∃j,M.mem j α) (rs : M.mem R S)
    (pu : M.mem P U) (old : ∀Y,M.mem Y P ↔ M.mem Y V ∧ M.MemberSubset Y R)
    (gu : M.mem G U) (fn : M.IsSetFunctionFromTo J G R P) (onto : M.IsSetSurjectiveOnto J G R P) :
    ∃ B,M.mem B U ∧ M.MemberSubset B R ∧ ¬M.mem B V ∧
      (∀r Y,Rd_entry_d r Y G → GhNormFamilyRow (M:=M) w R f g B r Y) ∧
      (∀Y,(M.mem Y V ∧ M.MemberSubset Y R) ↔ ∃r,M.mem r R ∧ GhNormFamilyRow (M:=M) w R f g B r Y) ∧
      ∀Y,M.mem Y V → M.MemberSubset Y R → Reduces (M:=M) w R Y B ∧ ¬GhSignedReducible Z R I B Y := by
  have tv := ja_transitive_l S K₁ ss stage.2
  have rv := ja_seed_l S K₁ stage.2 R rs
  have rud := gh_flat_closed_stage Z stage nz
  obtain ⟨_,_,wv,_⟩ := gh_rud_closed_real_core Z real rud rv
  have sub := (jh_step_spec_l K₁ step).2.1
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  have fv := tv R rv f ((real.2 f).mpr (fn0_function_l K idx.fst))
  have gv := tv R rv g ((real.2 g).mpr (fn0_function_l K idx.snd))
  let φ : Delta0UnarySchema 6 := {
    code := closedₛ jumpCut_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest
    delta0 := deltaₛ .existsMem _ <| .existsMem _ <| .existsMem _ <| .conj (gh_norm_successor_pair_delta ..) <| .conj (rd_entry0_delta_l ..) (.mem ..) }
  let ρ : Env M 6 := ⟨fun j=>[w,R,f,g,P,G].get j,fun _=>w⟩
  obtain ⟨B,bu,cb⟩ := gh_norm_successor_separation Z tv step (sub R rv) φ ρ
    (Fin.cases (sub w wv) (Fin.cases (sub R rv) (Fin.cases (sub f fv) (Fin.cases (sub g gv) (Fin.cases pu (Fin.cases gu fun j=>j.elim0))))))
  have cut c : M.mem c B ↔ M.mem c R ∧ JumpCut (M:=M) w R f g P G c := by
    rw [cb];simp only [φ,schema_eval,jumpCut_sat_l Z.1];rfl
  have br : M.MemberSubset B R := fun c cb=>(cut c).mp cb |>.1
  have row r Y (ry : Rd_entry_d r Y G) : GhNormFamilyRow (M:=M) w R f g B r Y := by
    have rr := fn.input_mem_of_pairMember ry
    have yp := fn.output_mem_of_pairMember ry
    refine ⟨((old Y).mp yp).2,fun x xr=>⟨?_,?_⟩⟩
    · intro xy
      obtain ⟨c,pc⟩ := gh_codePair_exists Z real.1 idx (rf r rr) (rf x xr)
      exact ⟨c,(cut c).mpr ⟨(real.2 c).mpr (fn0_function_l K pc.1),r,rr,x,xr,Y,yp,pc,ry,xy⟩,pc⟩
    · rintro ⟨c,cb,pc⟩
      obtain ⟨_,s,sr,z,zr,T,_,pc',st,zt⟩ := (cut c).mp cb
      obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf r rr) (rf x xr) (rf s sr) (rf z zr) pc pc'
      exact fn.1.2 _ _ _ st ry ▸ zt
  have exactRows Y : (M.mem Y V ∧ M.MemberSubset Y R) ↔ ∃r,M.mem r R ∧ GhNormFamilyRow (M:=M) w R f g B r Y := by
    constructor
    · intro h
      obtain ⟨r,rr,ry⟩ := onto Y ((old Y).mpr h)
      exact ⟨r,rr,row r Y ry⟩
    · rintro ⟨r,rr,valid⟩
      obtain ⟨Y',yp,ry⟩ := fn.2.2 r rr
      obtain ⟨V₀,_,un⟩ := gh_norm_family_row_exists_unique Z w R f g B r
      have eq : Y'=Y := (un Y' (row r Y' ry)).trans (un Y valid).symm
      exact eq ▸ (old Y').mp yp
  have out : ¬M.mem B V := by
    intro bv
    let ψ : Delta0UnarySchema 4 := {
      code := closedₛ jumpDiag_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
      delta0 := deltaₛ .neg (.existsMem _ (gh_norm_successor_pair_delta ..)) }
    let η : Env M 4 := ⟨fun j=>[w,f,g,B].get j,fun _=>w⟩
    obtain ⟨Y,yv,hY⟩ := level_sep Z ss stage nz rv ψ η (Fin.cases wv (Fin.cases fv (Fin.cases gv (Fin.cases bv fun j=>j.elim0))))
    have diag r : M.mem r Y ↔ M.mem r R ∧ ¬∃c,M.mem c B ∧ GhCodePair w f g r r c := by
      rw [hY];simp only [ψ,schema_eval,jumpDiag_sat_l Z.1];rfl
    obtain ⟨r,rr,same⟩ := (exactRows Y).mp ⟨yv,fun r ry=>((diag r).mp ry).1⟩
    have no : ¬M.mem r Y := fun ry=>((diag r).mp ry).2 ((same.2 r rr).mp ry)
    exact no ((diag r).mpr ⟨rr,fun yes=>no ((same.2 r rr).mpr yes)⟩)
  refine ⟨B,bu,br,out,row,exactRows,fun Y yv yr=>?_⟩
  obtain ⟨r,rr,same⟩ := (exactRows Y).mp ⟨yv,yr⟩
  exact ⟨gh_norm_row_continuous Z real idx rr same,
    fun back=>out (gh_norm_rud_signed_downward Z real idx words tv rud rv yv br yr back)⟩

#print axioms gh_norm_row_continuous
#print axioms gh_norm_real_jump_family
end UltimateL.Intro.RankMarker
