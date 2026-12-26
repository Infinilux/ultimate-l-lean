import UltimateL_WoodinGHNativeSemiscale
import UltimateL_WoodinGHCountableTraceStage
import UltimateL_WoodinGHFixedSplit
import UltimateL_WoodinGHFullReals

/-! Countably many different UB comparison sets suffice in the trace
model. Their joint code is constructed using ambient countable-union
closure, without assuming that their sequence, their scale, or any
ordinal-valued norm graph lies in the trace model. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Pmax
open UltimateL.Sealing LargeCardinal Internal UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {N M : Structure.{0}} (W : N.Models ZF) (C : M.Models ZFC) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "Z" => ZFC.models_zf_l C
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

private set_predicate GhTagRealRow / ghTagRealRow_m (w R l h i A z) in N :=
  ⟪∃ c ∈ R, ∃ d ∈ A, (∀ n ∈ w, rd_entry0_sat_l(n,i,c)) ∧ GhFixedSplit(w,l,h,z,c,d)⟫

private theorem tag_delta {n} (w R l h i A z : Term n) : (ghTagRealRow_m w R l h i A z).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (.forallMem _ (rd_entry0_delta_l ..)) (ghFixedSplit_delta ..)))

private set_predicate GhTagFamilyAt / ghTagFamilyAt_m (w R l h F i B) in N :=
  ⟪∃ A, rd_entry0_sat_l(i,A,F) ∧ ∀ z, z ∈ B ↔ z ∈ R ∧ GhTagRealRow(w,R,l,h,i,A,z)⟫

include W C in
private theorem tag_image (w R l h i A z : N.Domain) :
    GhTagRealRow (N:=N) w R l h i A z ↔
      GhTagRealRow (N:=M) (e.map w) (e.map R) (e.map l) (e.map h) (e.map i) (e.map A) (e.map z) := by
  let ρ : Env N 7 := ⟨fun k => [w,R,l,h,i,A,z].get k, fun _ => z⟩
  exact (ghTagRealRow_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)).symm.trans
    ((delta0_image_l e.map e.inj e.full (tag_delta ..) ρ).trans (ghTagRealRow_sat_l Z.1 (image_env_l e.map ρ)
      (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)))

/-- A ZFC upper model's countable family of **individual** UB sets has
one native joined code whenever the lower real sets are exactly the
upper UB sets. The internal sequence of UB sets is needed only upstairs.
The two clocks used in the upper Baire construction are the images of the
lower clocks; no arithmetic absoluteness of the splitting predicate is
postulated. -/
theorem gh_trace_join_ub_rows {w R : N.Domain} {F Y : M.Domain}
    (real : Baire_d I w R) (upper : Baire_d J (e.map w) (e.map R))
    (trace : ∀ A, M.MemberSubset A (e.map R) →
      (UniversalBaire (M:=M) (e.map w) (e.map R) A ↔ ∃ a, e.map a = A))
    (fam : Fn0_d (e.map w) Y F)
    (ubs : ∀ i A, Rd_entry_d i A F → M.MemberSubset A (e.map R) ∧
      UniversalBaire (M:=M) (e.map w) (e.map R) A) :
    ∃ K : N.Domain, ∀ i A c d z, Rd_entry_d (e.map i) A F → N.mem c R → N.mem d R → N.mem z R →
      (∀ n, N.mem n w → Rd_entry_d n i c) → GhSplit W w z c d →
      (N.mem z K ↔ M.mem (e.map d) A) := by
  obtain ⟨l,h,cl⟩ := gh_clock_exists W real.1
  have clocks : GhDigits W w l h := ⟨cl.turns.left.1,cl.turns.right.1,cl.left_read,cl.right_read⟩
  let w₁ := e.map w
  let R₁ := e.map R
  let L₁ := e.map l
  let H₁ := e.map h
  obtain ⟨P,power⟩ := ZF.exists_powerSet Z R₁
  obtainₛ G,gf,rd := ⟪i ∈ w₁ ↦ B ∈ P | GhTagFamilyAt(w₁,R₁,L₁,H₁,F,i,B)⟫ using J
  case total =>
    intro i iw
    obtain ⟨A,_,iA⟩ := fam.2.1 i iw
    obtainₛ B,cut := ⟪z ∈ R₁ | GhTagRealRow(w₁,R₁,L₁,H₁,i,A,z)⟫
    exact ⟨B,A,iA,cut⟩
  case unique =>
    rintro i _ B B' ⟨A,iA,cut⟩ ⟨A',iA',cut'⟩
    obtain rfl := (fn0_function_l (ZF.modelsKP Z) fam).1.2 i A A' iA iA'
    exact Z.1.eq_of_same_members _ _ fun z => (cut z).trans (cut' z).symm
  case bound =>
    rintro i B _ ⟨_,_,cut⟩
    exact (power B).mpr fun z zb => ((cut z).mp zb).1
  have rowub i U (iU : Rd_entry_d i U G) : UniversalBaire (M:=M) w₁ R₁ U := by
    obtain ⟨iw,A,iA,cut⟩ := (rd i U).mp iU
    have small : M.MemberSubset U R₁ := fun z zu => ((cut z).mp zu).1
    apply (trace U small).mpr
    obtain ⟨i',_,rfl⟩ := (e.full w i).mp iw
    obtain ⟨a,rfl⟩ := (trace A (ubs _ _ iA).1).mp (ubs _ _ iA).2
    obtainₛ b,inner := ⟪z ∈ R | GhTagRealRow(w,R,l,h,i',a,z)⟫
    refine ⟨b,Z.1.eq_of_same_members _ _ fun z => ⟨?_,?_⟩⟩
    · intro zb
      obtain ⟨y,yb,rfl⟩ := (e.full b z).mp zb
      obtain ⟨yr,cond⟩ := (inner y).mp yb
      exact (cut _).mpr ⟨e.mem.mpr yr,(tag_image W C e w R l h i' a y).mp cond⟩
    · intro zu
      obtain ⟨y,yr,rfl⟩ := (e.full R z).mp (small z zu)
      exact e.mem.mpr ((inner y).mpr ⟨yr,(tag_image W C e w R l h i' a y).mpr ((cut _).mp zu).2⟩)
  obtainₛ U,us := ⟪z ∈ R₁ | ∃ i B, rd_entry0_sat_l(i,B,G) ∧ z ∈ B⟫
  have un z : M.mem z U ↔ ∃ i B, Rd_entry_d i B G ∧ M.mem z B := by
    refine (us z).trans ⟨And.right,fun ⟨i,B,iB,zb⟩ => ?_⟩
    obtain ⟨_,_,_,cut⟩ := (rd i B).mp iB
    exact ⟨((cut z).mp zb).1,i,B,iB,zb⟩
  have unionUB := ub_countable_union_of_graph C upper.1 (fn0_of_function_l (ZF.modelsKP Z) gf) rowub un
  obtain ⟨K,eq⟩ := (trace U (fun z zu => ((us z).mp zu).1)).mp unionUB
  refine ⟨K,?_⟩
  intro i A c d z iA cr dr zr con split
  have iw := e.mem.mp (fam.bound_l iA).1
  obtain ⟨a,rfl⟩ := (trace A (ubs _ _ iA).1).mp (ubs _ _ iA).2
  have fixed := (gh_fixed_split W real clocks zr cr dr).mpr split
  constructor
  · intro zk
    obtain ⟨j,B,jB,zb⟩ := (un (e.map z)).mp (eq ▸ e.mem.mpr zk)
    obtain ⟨jw,A,jA,cut⟩ := (rd j B).mp jB
    obtain ⟨k,kw,rfl⟩ := (e.full w j).mp jw
    obtain ⟨b,rfl⟩ := (trace A (ubs _ _ jA).1).mp (ubs _ _ jA).2
    have hrow := (tag_image W C e w R l h k b z).mpr ((cut _).mp zb).2
    obtain ⟨c',c'r,d',d'b,con',fixed'⟩ := hrow
    have d'r := e.mem.mp ((ubs _ _ jA).1 _ (e.mem.mpr d'b))
    obtain ⟨rfl,rfl⟩ := gh_split_eq W real.1 split ((gh_fixed_split W real clocks zr c'r d'r).mp fixed')
    obtain ⟨n,_,nw⟩ := real.1.1.1
    obtain rfl := ((real.2 c).mp cr).1.2 _ _ _ (con n nw) (con' n nw)
    obtain eqAB := (fn0_function_l (ZF.modelsKP Z) fam).1.2 _ _ _ jA iA
    exact eqAB ▸ (e.mem.mpr d'b)
  · intro da
    obtain ⟨B,_,jB⟩ := gf.2.2 (e.map i) (e.mem.mpr iw)
    obtain ⟨_,A',iA',cut⟩ := (rd _ B).mp jB
    obtain rfl := (fn0_function_l (ZF.modelsKP Z) fam).1.2 _ _ _ iA' iA
    have raw : GhTagRealRow (N:=N) w R l h i a z := ⟨c,cr,d,e.mem.mp da,con,fixed⟩
    exact e.mem.mp (eq.symm ▸ ((un _).mpr ⟨_,B,jB,(cut _).mpr ⟨e.mem.mpr zr,
      (tag_image W C e w R l h i a z).mp raw⟩⟩))

#print axioms gh_trace_join_ub_rows

/-- Reading the even/odd real pairing commutes with the inclusion. In
particular this works for models with externally nonstandard naturals:
the arithmetic step is the finite-recursion transfer, not external
induction over the model's natural numbers. -/
private theorem split_up {w R z x y : N.Domain} (real : Baire_d I w R) (upper : Baire_d J (e.map w) (e.map R))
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

/-- An ordinary scale in V whose norms are *individually* universally
Baire, as in Goldberg--Hathaway Definition 2.16.
Binary comparisons use real interleaving; the sequence of the individual
codes and the ordinal vectors live only in V. -/
def GhIndividuallyUBScale (w R B : M.Domain) : Prop :=
  ∃ κ S V F Y : M.Domain, M.IsOrdinal κ ∧ M.IsFunctionSpace J S w κ ∧ M.IsSetFunctionFromTo J V B S ∧
    ScaleCoordinateLimit w κ B V ∧ Fn0_d w Y F ∧
    (∀ i A, Rd_entry_d i A F → M.MemberSubset A R ∧ UniversalBaire (M:=M) w R A) ∧
    ∀ i A d x y g h a b, Rd_entry_d i A F → M.mem d R → M.mem x B → M.mem y B →
      GhSplit Z w d x y → Rd_entry_d x g V → Rd_entry_d y h V → Rd_entry_d i a g → Rd_entry_d i b h →
        (M.mem d A ↔ a=b ∨ M.mem a b)

/-- The actual trace pointclass: every ordinary UB scale in V yields a
Suslin representation in the specific AD candidate D=L(Γ∞,R). Closure
under such scales is a source theorem, not an extra property of the
trace identity. No conclusion is claimed for an arbitrary smaller L(A,R). -/
theorem gh_trace_suslin_of_ub_scale {w R Γ S : M.Domain} (real : Baire_d J w R)
    (top : TopGamma (M:=M) w R Γ) (tr : Trace (M:=M) R Γ) (t : Seed (M:=M) Γ R S) :
    let D := relativeModel Z S
    let V := la_model_zf_l S Z t.transitive
    let U := t.real Z
    ∀ B : D.Domain, D.MemberSubset B U → GhIndividuallyUBScale C w R B.val →
    ∃ w₀ θ P F T : D.Domain, Baire_d (kp_pair_l (ZF.modelsKP V)) w₀ U ∧ D.IsOrdinal θ ∧
      D.IsCartesianProduct (kp_pair_l (ZF.modelsKP V)) P w₀ θ ∧ Fseq_space_d (kp_pair_l (ZF.modelsKP V)) w₀ P F ∧
      Tree_d F T ∧ ∀ x, Tp_projection_d (kp_pair_l (ZF.modelsKP V)) w₀ w₀ P F T x ↔ D.mem x B := by
  intro D V U B sub sc
  let j := la_inner_l Z t.transitive
  let m : FullMap D M := ⟨Subtype.val,j.inj,j.full⟩
  obtain ⟨w₀,small⟩ := Wadge.reflect_reals Z V j (r:=U) real
  obtain rfl : w=m.map w₀ := real.1.eq_l Z.1 (image_omega_kp_l m.map m.inj m.full V (ZF.modelsKP Z) small.1)
  have big : Baire_d J (m.map w₀) (m.map U) := real
  obtain ⟨p,S',pr,tc,law⟩ := tr
  have seed' : Seed (M:=M) Γ R S' := ⟨p,fun x => (pr x).trans or_comm,tc⟩
  obtain rfl := t.unique Z seed'
  have closure A (ar : M.MemberSubset A (m.map U)) :
      UniversalBaire (M:=M) (m.map w₀) (m.map U) A ↔ ∃ a, m.map a = A := by
    constructor
    · intro ub
      exact ⟨⟨A,((law A).mp ((top A).mpr ⟨ar,ub⟩)).2⟩,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ((top _).mp ((law _).mpr ⟨ar,a.property⟩)).2
  obtain ⟨κ,Q,v,F,Y,ord,space,vec,limit,fam,ub,compare⟩ := sc
  obtain ⟨K,read⟩ := gh_trace_join_ub_rows V C m small big closure fam ub
  have joint : GhJoinedScaleCode V m w₀ U B K v := by
    intro i x y z g h a b iw xb yb zr triple xg yh ia ib
    obtain ⟨A,_,iA⟩ := fam.2.1 (m.map i) (m.mem.mpr iw)
    obtain ⟨c,cr,d,dr,con,spl,tag⟩ := triple
    exact (read i A c d z iA cr dr zr con tag).trans (compare _ A _ _ _ g h a b iA
      (m.mem.mpr dr) (m.mem.mpr xb) (m.mem.mpr yb) (split_up V C m small big dr (sub _ xb) (sub _ yb) spl) xg yh ia ib)
  obtain ⟨θ,P,F',T,ot,prod,fs,tree,proj⟩ := gh_native_suslin_of_joined_scale V Z m small
    (gh_choice_of_full_reals V C m small big) sub ord space vec limit joint
  exact ⟨w₀,θ,P,F',T,small,ot,prod,fs,tree,proj⟩

#print axioms gh_trace_suslin_of_ub_scale


/-- The *same* AD overmodel works for every real set of the smaller
L(A,R). This is the precise within-scales input; the original payoff is
identified pointwise, rather than replaced by a Wadge-equivalent payoff. -/
theorem gh_trace_common_ad_scale_cover {w R Γ A S T : M.Domain}
    (count : ∃ f : Nat → M.Domain, Function.Surjective f) (pc : Wd_proper_d (pairs C))
    (real : Baire_d J w R) (top : TopGamma (M:=M) w R Γ) (tr : Trace (M:=M) R Γ)
    (sub : M.MemberSubset A R) (ub : UniversalBaire (M:=M) w R A)
    (small : Seed (M:=M) A R S) (big : Seed (M:=M) Γ R T)
    (source : ∀ B, M.MemberSubset B R → UniversalBaire (M:=M) w R B →
      GhIndividuallyUBScale C w R B) :
    let L := relativeModel Z S
    let D := relativeModel Z T
    let WD := la_model_zf_l T Z big.transitive
    let P := kp_pair_l (ZF.modelsKP WD)
    D.SatisfiesSentence Axioms.ad_axiom ∧
      ∃ e : FullMap L D, (∀ x, (e.map x).val = x.val) ∧ e.map (small.real Z) = big.real Z ∧
      ∀ B, L.MemberSubset B (small.real Z) → ∃ v θ Q F U : D.Domain,
        Baire_d P v (big.real Z) ∧ D.IsOrdinal θ ∧ D.IsCartesianProduct P Q v θ ∧ Fseq_space_d P v Q F ∧
          Tree_d F U ∧ ∀ x, Tp_projection_d P v v Q F U x ↔ D.mem x (e.map B) := by
  intro L D WD P
  have ad := Wadge.trace_ad C count pc real top tr big
  obtain ⟨p,T',pr,tc,law⟩ := tr
  have seed' : Seed (M:=M) Γ R T' := ⟨p,fun x => (pr x).trans or_comm,tc⟩
  have eq := big.unique Z seed'
  have memA : La_d T A := eq.symm ▸ ((law A).mp ((top A).mpr ⟨sub,ub⟩)).2
  obtain ⟨e,same⟩ := Wadge.common_map Z small big memA
  have sameReal : e.map (small.real Z) = big.real Z := Subtype.ext (same _)
  refine ⟨ad,e,same,sameReal,?_⟩
  intro B br
  have er : D.MemberSubset (e.map B) (big.real Z) := sameReal ▸ ((image_subset_iff_l e.map e.inj e.full).mpr br)
  have j := la_inner_l Z big.transitive
  have sr : M.MemberSubset (e.map B).val R := (image_subset_iff_l _ j.inj j.full).mpr er
  have hit : La_d T' (e.map B).val := eq ▸ (e.map B).property
  have u := ((top _).mp ((law _).mpr ⟨sr,hit⟩)).2
  apply gh_trace_suslin_of_ub_scale C real top
    (show Trace (M:=M) R Γ from ⟨p,T',pr,tc,law⟩) big (e.map B) er (source _ sr u)

#print axioms gh_trace_common_ad_scale_cover

end UltimateL.Intro.RankMarker
