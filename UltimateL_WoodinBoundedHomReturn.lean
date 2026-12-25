import UltimateL_WoodinBoundedProjectionReturn
import UltimateL_WoodinGHSteelTrangRealHull

/-!
# From an actual bounded Hom pair to the original marked test

The input concerns a pair in a *bounded extension* and the actual
positive projection restricted to standard derived reals. The original
model does not supply a tree, a complementary set, an enumeration of
a poset or the successful witness. The hypothesis that a successful
bounded pair exists is NOT proved here.
-/
namespace UltimateL.Intro.WeakCollapse.ProductLevy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Pmax Relative
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows
open OrdinaryMeasures UltimateL.Intro.RankMarker
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ K P U : M.Domain} {G : M.Domain → Prop}
    (hi : Levy Z w δ K P U) (g : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l (Levy.poset Z hi) Z g
local_alias "IE" => kp_pair_l (ZF.modelsKP ZE)
variable {e : FullMap M E} (eg : ∀ z, Gval_d M P U P G z (e.map z))
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=δ) C e

/-- Standard bounded absolute-complement witness. No assumption on all
the reals of the endpoint and no separately given negative answers. -/
def RStarHomBirth (X : E.Domain) : Prop :=
  ∃ s : Stage, ∃ Ω Q F T S : s.model.Domain,
    s.model.IsOrdinal Ω ∧
    s.model.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) Q (s.j.map w) Ω ∧
    Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) (s.j.map w) Q F ∧
    Tree_d F T ∧ Tree_d F S ∧
    SmallComplement (ZFC.models_zf_l s.zfc) (s.j.map δ) (s.j.map w) Q F T S ∧
    ∀ x, E.mem x X ↔ StandardRStar Z w δ P U G x ∧
      Tp_projection_d IE (e.map w) (e.map w) (s.i.map Q) (s.i.map F) (s.i.map T) x

variable {N V : Structure.{0}} (ZN : N.Models ZF) (ZV : V.Models ZF)
    (k : FullMap M N) (i : FullMap E V) (j : FullMap N V)
    (square : ∀ x, i.map (e.map x) = j.map (k.map x))
    {R : N.Domain} (real : Baire_d (kp_pair_l (ZF.modelsKP ZN)) (k.map w) R)
    (dc : Dc_d (kp_pair_l (ZF.modelsKP ZN)) (k.map w))
    {Rₑ : E.Domain} (star : ∀ x, E.mem x Rₑ ↔ StandardRStar Z w δ P U G x)
    (align : i.map Rₑ = j.map R)
include hi g eg ZV square real dc star align

set_option maxHeartbeats 1000000 in
/-- Both trees, both sets and their common ordinal alphabet return.
The original collapse may have countable cofinality. -/
theorem bounded_hom_returns_scs (hw : M.IsOmega w) (card : M.IsUncountableCardinal I w δ)
    {X : E.Domain} (birth : RStarHomBirth C hi g (e:=e) X) :
    ∃ D, j.map D = i.map X ∧ GhTwoSuslin ZN (k.map w) R D := by
  obtain ⟨s,Ω,Q,F,T,S,ord,cart,words,tr,op,all,read⟩ := birth
  obtain ⟨Ω₀,oo,rfl⟩ := every_ordinal_old Z (Levy.poset Z s.low) s.gen s.j s.ground ord
  let W := ZFC.models_zf_l s.zfc
  obtain ⟨Q₀,q⟩ := ZF.exists_cartesianProduct Z I w Ω₀
  obtain ⟨F₀,fs⟩ := ZF.fseq_space_exists_l I Z hw Q₀
  have q' := image_product_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W))
    s.j.map s.j.inj s.j.full q
  obtain rfl : Q = s.j.map Q₀ := W.1.eq_of_same_members _ _ (fun x => (cart x).trans (q' x).symm)
  have ws := image_omega_kp_l s.j.map s.j.inj s.j.full Z (ZF.modelsKP W) hw
  have fs' := image_fseq_l Z W s.j.map s.j.inj s.j.full hw ws fs
  obtain rfl : F = s.j.map F₀ := W.1.eq_of_same_members _ _ (fun x => (words x).trans (fs' x).symm)
  obtain ⟨_,_,_,_,B,L,signs,_,_⟩ := realize_bounded_pair C hi g eg hw card star s ord cart words tr op all
  have bx : B = X := ZE.1.eq_of_same_members B X fun x => by
    rw [signs.pos,read,s.square,s.square]
    exact stage_projection_eq_rstar C hi g eg hw card.1.1 s q fs tr x
  subst B
  obtain ⟨Y,D,yt,_,sub,dx,dy⟩ :=
    bounded_projection_return C hi g eg ZN ZV k i j square real dc hw card s star align q fs tr signs.pos
  obtain ⟨Y',D',yt',_,_,dl,dy'⟩ :=
    bounded_projection_return C hi g eg ZN ZV k i j square real dc hw card s star align q fs op signs.neg
  have ordn := image_ordinal_l k.map k.inj k.full Z.1
    (fun _ => KP.mem_minimal_exists_d (ZF.modelsKP ZN)) oo
  have qn := image_product_l (hEN:=ZN.1) (hPN:=KP.exists_pair (ZF.modelsKP ZN))
    k.map k.inj k.full q
  have fn := image_fseq_l Z ZN k.map k.inj k.full hw real.1 fs
  refine ⟨D,dx,sub,D',k.map Ω₀,k.map Ω₀,?_,ordn,⟨k.map Q₀,k.map F₀,Y,qn,fn,yt,dy⟩,
    ordn,k.map Q₀,k.map F₀,Y',qn,fn,yt',dy'⟩
  intro y
  rw [← j.mem,← j.mem,← j.mem,dl,← align,dx]
  constructor
  · intro yl
    obtain ⟨x,xl,yx⟩ := (i.full L _).mp yl
    rw [← yx,i.mem,i.mem]
    exact ⟨(signs.cover _).mpr (.inr xl),fun pos => signs.disjoint _ pos xl⟩
  · rintro ⟨yr,no⟩
    obtain ⟨x,xr,yx⟩ := (i.full Rₑ _).mp yr
    rw [← yx,i.mem] at no ⊢
    exact ((signs.cover x).mp xr).resolve_left no

#print axioms bounded_hom_returns_scs



/-- Exact fixed parameters. The upper test is evaluated on the image
of ℝ*, not on the Baire set of V. Its witness need not equal the one
originally witnessing nonemptiness in N. -/
theorem bounded_hom_fixed_witness (hw : M.IsOmega w) (card : M.IsUncountableCardinal I w δ) {x f h : N.Domain}
    {X : E.Domain} (birth : RStarHomBirth C hi g (e:=e) X)
    (pass : GhFixedGoal (M:=V) (j.map x) (j.map f) (j.map h) (i.map X) (i.map Rₑ)) :
    ∃ D, j.map D = i.map X ∧ GhFixedGoal (M:=N) x f h D R ∧ GhTwoSuslin ZN (k.map w) R D := by
  obtain ⟨D,eq,trees⟩ := bounded_hom_returns_scs C hi g eg ZN ZV k i j square real dc star align hw card birth
  rw [align,← eq] at pass
  refine ⟨D,eq,?_,trees⟩
  unfold GhFixedGoal at pass ⊢
  rw [rt_truth_of_full_real_set j]
  have row : j.map ∘ (fun t : Fin 3 => [x,f,h].get t) =
      (fun t => [j.map x,j.map f,j.map h].get t) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun t => Fin.elim0 t))))
  rw [row]
  exact pass

/-- The remaining birth implication has a single positive-test target.
It is not supplied by the existence of the extension comparison. -/
theorem gh_marked_scs_of_bounded_hom (hw : M.IsOmega w) (card : M.IsUncountableCardinal I w δ) (x f h : N.Domain)
    (locate : (∃ D, N.MemberSubset D R ∧ GhFixedGoal (M:=N) x f h D R) →
      ∃ X, RStarHomBirth C hi g (e:=e) X ∧
        GhFixedGoal (M:=V) (j.map x) (j.map f) (j.map h) (i.map X) (i.map Rₑ)) :
    GhMarkedSCSBasis ZN (k.map w) R x f h := by
  intro start
  obtain ⟨X,birth,pass⟩ := locate start
  obtain ⟨D,_,goal,trees⟩ :=
    bounded_hom_fixed_witness C hi g eg ZN ZV k i j square real dc star align hw card birth pass
  exact ⟨D,goal,trees⟩

#print axioms bounded_hom_fixed_witness
#print axioms gh_marked_scs_of_bounded_hom
end UltimateL.Intro.WeakCollapse.ProductLevy
