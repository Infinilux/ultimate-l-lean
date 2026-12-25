import UltimateL_WoodinGHTraceScaleJoin
import UltimateL_CommonOuter

/-! The joined *source norm ordering* lives in the UB trace D but cannot
already lie in the original N in the hard no-positive-tree branch.
This is about the actual chosen scale, not the smaller requested
section-height comparison C. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Pmax
open UltimateL.Sealing LargeCardinal Internal UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
section Lift
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
-- This is the ZF-to-ZF version (the original trace_join module
-- uses the same calculation privately with an upper ZFC model).
private theorem split_lifts {w R z x y : N.Domain} (real : Baire_d I w R) (upper : Baire_d J (e.map w) (e.map R))
    (zr : N.mem z R) (xr : N.mem x R) (yr : N.mem y R) (split : GhSplit W w z x y) :
    GhSplit Z (e.map w) (e.map z) (e.map x) (e.map y) := by
  obtain ⟨l,h,cl⟩ := gh_clock_exists W real.1
  have clock : GhDigits W w l h := ⟨cl.turns.left.1,cl.turns.right.1,cl.left_read,cl.right_read⟩
  have up : GhDigits Z (e.map w) (e.map l) (e.map h) := by
    refine ⟨image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full clock.1,
      image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full clock.2.1,?_,?_⟩
    · intro i n ent
      obtain ⟨j,v,jv,rfl,rfl⟩ := (image_entries_l e.map e.full clock.1.1.1 i n).mp ent
      exact image_nat_add_l W Z e.map e.inj e.full real.1 (clock.1.input_mem_of_pairMember jv) (cl.left_read _ _ jv)
    · intro i n ent
      obtain ⟨j,v,jv,rfl,rfl⟩ := (image_entries_l e.map e.full clock.2.1.1.1 i n).mp ent
      obtain ⟨k,kw,add,succ⟩ := cl.right_read _ _ jv
      exact ⟨e.map k,e.mem.mpr kw,image_nat_add_l W Z e.map e.inj e.full real.1 (clock.2.1.input_mem_of_pairMember jv) add,
        image_successor_l (hEN:=Z.1) e.map e.inj e.full W.1 succ⟩
  have native := (gh_fixed_split W real clock zr xr yr).mpr split
  let ρ : Env N 6 := ⟨fun j => [w,l,h,z,x,y].get j,fun _ => z⟩
  have upread : GhFixedSplit (e.map w) (e.map l) (e.map h) (e.map z) (e.map x) (e.map y) := by
    apply (ghFixedSplit_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mp
    apply (delta0_image_l e.map e.inj e.full (ghFixedSplit_delta ..) ρ).mp
    exact (ghFixedSplit_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mpr native
  exact (gh_fixed_split Z upper up (e.mem.mpr zr) (e.mem.mpr xr) (e.mem.mpr yr)).mp upread


include W Z in
theorem gh_norm_triple_lifts {w R i u v z : N.Domain} (ba : Baire_d I w R)
    (upper : Baire_d J (e.map w) (e.map R)) (ur : N.mem u R) (vr : N.mem v R)
    (zr : N.mem z R) (h : GhNormTriple W w R i u v z) :
    GhNormTriple Z (e.map w) (e.map R) (e.map i) (e.map u) (e.map v) (e.map z) := by
  obtain ⟨c,cr,d,dr,cst,split,tag⟩ := h
  refine ⟨e.map c,e.mem.mpr cr,e.map d,e.mem.mpr dr,?_,
    split_lifts W Z e ba upper dr ur vr split,split_lifts W Z e ba upper zr cr dr tag⟩
  intro k kw
  obtain ⟨j,jw,rfl⟩ := (e.full w k).mp kw
  exact Measure.mapped_edge e (cst _ jw)
end Lift

variable {N D M : Structure.{0}} (W : N.Models ZF) (V : D.Models ZF)
  (C : M.Models ZFC) (e : FullMap N D) (u : FullMap D M)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "P" => kp_pair_l (ZF.modelsKP V)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "v" => FullMap.composed e u

/-- Use the actual outer row graph F of one particular scale. Its joined
code is constructed, not assumed; rows are actual UB subsets of reals.
Even modulo arbitrary values away from well-formed inputs, NO N-code is
possible when the original N has no positive tree for E. -/
theorem gh_actual_source_join_escapes {w R E : N.Domain}
    (real : Baire_d I w R) (realD : Baire_d P (e.map w) (e.map R))
    (big : Baire_d J (v.map w) (v.map R)) (sub : N.MemberSubset E R)
    (trace : ∀ A, M.MemberSubset A (v.map R) →
      (UniversalBaire (M:=M) (v.map w) (v.map R) A ↔ ∃ a, u.map a=A))
    {κ S Vect F Y : M.Domain} (ord : M.IsOrdinal κ)
    (space : M.IsFunctionSpace J S (v.map w) κ)
    (vec : M.IsSetFunctionFromTo J Vect (v.map E) S)
    (limit : ScaleCoordinateLimit (v.map w) κ (v.map E) Vect)
    (fam : Fn0_d (v.map w) Y F)
    (ubs : ∀ i A, Rd_entry_d i A F → M.MemberSubset A (v.map R) ∧
      UniversalBaire (M:=M) (v.map w) (v.map R) A)
    (compare : ∀ i A d x y g h a b, Rd_entry_d i A F → M.mem d (v.map R) →
      M.mem x (v.map E) → M.mem y (v.map E) → GhSplit Z (v.map w) d x y →
      Rd_entry_d x g Vect → Rd_entry_d y h Vect → Rd_entry_d i a g → Rd_entry_d i b h →
      (M.mem d A ↔ a=b ∨ M.mem a b))
    (noTree : ¬ ∃ θ Q B T, N.IsOrdinal θ ∧ N.IsCartesianProduct I Q w θ ∧
      Fseq_space_d I w Q B ∧ Tree_d B T ∧ ∀ x, Tp_projection_d I w w Q B T x ↔ N.mem x E) :
    (∃ K : D.Domain, D.MemberSubset K (e.map R) ∧ GhJoinedScaleCode V u (e.map w)
        (e.map R) (e.map E) K Vect ∧ ¬ ∃ k, e.map k=K) ∧
    (∀ k : N.Domain, ¬ GhJoinedScaleCode W v w R E k Vect) := by
  have none k (code : GhJoinedScaleCode W v w R E k Vect) : False :=
    noTree (gh_native_suslin_of_joined_scale W Z v real
      (gh_choice_of_full_reals W C v real big) sub ord space vec limit code)
  have subD : D.MemberSubset (e.map E) (e.map R) := (image_subset_iff_l e.map e.inj e.full).mpr sub
  obtain ⟨K₀,read⟩ := gh_trace_join_ub_rows V C u realD big trace fam ubs
  let r := e.map R
  obtainₛ K,cut := ⟪z ∈ r | z ∈ K₀⟫
  have code : GhJoinedScaleCode V u (e.map w) (e.map R) (e.map E) K Vect := by
    intro i x y z g h a b iw xe ye zr trip xg yh ia ib
    obtain ⟨A,_,iA⟩ := fam.2.1 (u.map i) (u.mem.mpr iw)
    obtain ⟨c,cr,d,dr,cst,spl,tag⟩ := trip
    exact ((cut z).trans ⟨And.right,fun hz => ⟨zr,hz⟩⟩).trans
      ((read i A c d z iA cr dr zr cst tag).trans (compare _ A _ _ _ g h a b iA (u.mem.mpr dr)
      (u.mem.mpr xe) (u.mem.mpr ye) (split_lifts V Z u realD big dr (subD _ xe) (subD _ ye) spl)
      xg yh ia ib))
  refine ⟨⟨K,fun z zk => ((cut z).mp zk).1,code,?_⟩,none⟩
  rintro ⟨k,hk⟩
  apply none k
  intro i x y z g h a b iw xe ye zr trip xg yh ia ib
  rw [← e.mem, hk]
  exact code (e.map i) (e.map x) (e.map y) (e.map z) g h a b
    (e.mem.mpr iw) (e.mem.mpr xe) (e.mem.mpr ye) (e.mem.mpr zr)
    (gh_norm_triple_lifts W V e real realD (sub _ xe) (sub _ ye) zr trip) xg yh ia ib

section Original
/-- Literal original seeds. The code J is an actual set of reals of
D=L(Γ,R), not a set of an auxiliary inner universe. The real set E is
unchanged under the inclusion from N=L(A,R). -/
theorem gh_original_trace_source_escape {w R A Γ S T : M.Domain}
    (real : Baire_d J w R) (top : TopGamma (M:=M) w R Γ)
    (tr : Trace (M:=M) R Γ) (ar : M.MemberSubset A R) (aub : UniversalBaire (M:=M) w R A)
    (small : Seed (M:=M) A R S) (big : Seed (M:=M) Γ R T) :
    let N₀ := relativeModel Z S
    let D₀ := relativeModel Z T
    let W₀ := la_model_zf_l S Z small.transitive
    let DZF := la_model_zf_l T Z big.transitive
    let u₀ : FullMap D₀ M := ⟨Subtype.val,(la_inner_l Z big.transitive).inj,(la_inner_l Z big.transitive).full⟩
    ∃ (e₀ : FullMap N₀ D₀) (w₀ : N₀.Domain), (∀ a, (e₀.map a).val=a.val) ∧
      Baire_d (kp_pair_l (ZF.modelsKP W₀)) w₀ (small.real Z) ∧
      e₀.map (small.real Z)=big.real Z ∧
      ∀ E : N₀.Domain, N₀.MemberSubset E (small.real Z) →
      GhIndividuallyUBScale C w R E.val →
      (¬ ∃ θ Q B T', N₀.IsOrdinal θ ∧ N₀.IsCartesianProduct (kp_pair_l (ZF.modelsKP W₀)) Q w₀ θ ∧
        Fseq_space_d (kp_pair_l (ZF.modelsKP W₀)) w₀ Q B ∧ Tree_d B T' ∧
        ∀ x, Tp_projection_d (kp_pair_l (ZF.modelsKP W₀)) w₀ w₀ Q B T' x ↔ N₀.mem x E) →
      ∃ K : D₀.Domain, ∃ Vect : M.Domain, D₀.MemberSubset K (big.real Z) ∧
        GhJoinedScaleCode DZF u₀ (e₀.map w₀) (big.real Z) (e₀.map E) K Vect ∧
        (¬ ∃ k : N₀.Domain, e₀.map k=K) ∧
        ∀ k : N₀.Domain, ¬ GhJoinedScaleCode W₀ (FullMap.composed e₀ u₀)
          w₀ (small.real Z) E k Vect := by
  intro N₀ D₀ W₀ DZF u₀
  obtain ⟨p,T',pr,tc,law⟩ := tr
  have seed' : Seed (M:=M) Γ R T' := ⟨p,fun x => (pr x).trans or_comm,tc⟩
  obtain rfl := big.unique Z seed'
  have aD : La_d T A := ((law A).mp ((top A).mpr ⟨ar,aub⟩)).2
  obtain ⟨e₀,fix⟩ := Wadge.common_map Z small big aD
  let smallMap := la_inner_l Z small.transitive
  obtain ⟨w₀,br⟩ := Wadge.reflect_reals Z W₀ smallMap (r:=small.real Z) real
  have wo : w₀.val=w := (image_omega_kp_l Subtype.val smallMap.inj smallMap.full W₀ (ZF.modelsKP Z) br.1).eq_l Z.1 real.1
  have er : e₀.map (small.real Z)=big.real Z := Subtype.ext (fix _)
  obtain ⟨wD,brD⟩ := Wadge.reflect_reals Z DZF (la_inner_l Z big.transitive) (r:=big.real Z) real
  have wd_eq : wD.val=w := (image_omega_kp_l Subtype.val (la_inner_l Z big.transitive).inj
    (la_inner_l Z big.transitive).full DZF (ZF.modelsKP Z) brD.1).eq_l Z.1 real.1
  have samew : e₀.map w₀=wD := Subtype.ext ((fix _).trans (wo.trans wd_eq.symm))
  have realD : Baire_d (kp_pair_l (ZF.modelsKP DZF)) (e₀.map w₀) (e₀.map (small.real Z)) := samew.symm ▸ er.symm ▸ brD
  let comp := FullMap.composed e₀ u₀
  have cw : comp.map w₀=w := (fix _).trans wo
  have cr : comp.map (small.real Z)=R := fix _
  have upper : Baire_d J (comp.map w₀) (comp.map (small.real Z)) := cw.symm ▸ cr.symm ▸ real
  have trace' B (sub : M.MemberSubset B (comp.map (small.real Z))) :
      UniversalBaire (M:=M) (comp.map w₀) (comp.map (small.real Z)) B ↔ ∃ a, u₀.map a=B := by
    rw [cw,cr]
    rw [cr] at sub
    constructor
    · intro h
      exact ⟨⟨B,((law B).mp ((top B).mpr ⟨sub,h⟩)).2⟩,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ((top _).mp ((law _).mpr ⟨sub,a.property⟩)).2
  refine ⟨e₀,w₀,fix,br,er,?_⟩
  intro E sub sc no
  have s' : GhIndividuallyUBScale C (comp.map w₀) (comp.map (small.real Z)) (comp.map E) :=
    cw.symm ▸ cr.symm ▸ (show comp.map E=E.val from fix _).symm ▸ sc
  obtain ⟨κ,Y,Vect,F,J',ord,sp,vec,lim,fam,ubs,cmp⟩ := s'
  obtain ⟨⟨K,kr,coded,out⟩,noNative⟩ := gh_actual_source_join_escapes W₀ DZF C e₀ u₀ br
    realD upper sub trace' ord sp vec lim fam ubs cmp no
  exact ⟨K,Vect,er ▸ kr,er ▸ coded,out,noNative⟩
end Original

#print axioms gh_actual_source_join_escapes
#print axioms gh_original_trace_source_escape
end UltimateL.Intro.RankMarker