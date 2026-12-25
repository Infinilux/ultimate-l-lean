import UltimateL_WoodinBoundedSubsetReturn

/-!
# Return an actual bounded tree and its projection on the original reals

The two full maps into V agree on ground sets, and V may have additional
reals. The signed projection will be computed in N, not in V. Only the
bounded tree has to return. The set of its answers is obtained by internal
separation and compared with the literal union by projection reflection
on each real individually.
-/
namespace UltimateL.Intro.WeakCollapse.ProductLevy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Pmax Relative
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows
open OrdinaryMeasures
universe u v z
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
variable {N : Structure.{v}} {V : Structure.{z}}
    (ZN : N.Models ZF) (ZV : V.Models ZF)
    (k : FullMap M N) (i : FullMap E V) (j : FullMap N V)
    (square : ∀ x, i.map (e.map x) = j.map (k.map x))
    {R : N.Domain} (real : Baire_d (kp_pair_l (ZF.modelsKP ZN)) (k.map w) R)
    (dc : Dc_d (kp_pair_l (ZF.modelsKP ZN)) (k.map w))
local_alias "IN" => kp_pair_l (ZF.modelsKP ZN)
local_alias "IV" => kp_pair_l (ZF.modelsKP ZV)
include hi g eg ZV square real dc

theorem bounded_tree_return (hw : M.IsOmega w) (card : M.IsUncountableCardinal I w δ) (s : Stage)
    (reach : ∀ x, StandardRStar Z w δ P U G x → V.mem (i.map x) (j.map R))
    {F : M.Domain} {T : s.model.Domain} (tree : Tree_d (s.j.map F) T) :
    ∃ Y, Tree_d (k.map F) Y ∧ j.map Y = i.map (s.i.map T) := by
  obtain ⟨Y,sub,eq⟩ := bounded_subset_return C hi g eg ZN ZV k i j square real dc reach hw card s tree.1
  have tr := image_tree_l (s.i.composed i).map (s.i.composed i).inj (s.i.composed i).full tree
  have tr' : Tree_d (j.map (k.map F)) (j.map Y) := by
    rw [eq,← square,← s.square]
    exact tr
  refine ⟨Y,⟨sub,?_⟩,eq⟩
  intro p hp q hq le
  exact j.mem.mp (tr'.2 _ (j.mem.mpr hp) _ (j.mem.mpr hq)
    ((image_subset_iff_l j.map j.inj j.full).mpr le))

/-- A set is not required to return in advance: the two projections
agree on all common reals, giving equality of the actual sets in V. -/
theorem bounded_projection_return (hw : M.IsOmega w) (card : M.IsUncountableCardinal I w δ) (s : Stage)
    {Rₑ X : E.Domain} (star : ∀ x, E.mem x Rₑ ↔ StandardRStar Z w δ P U G x)
    (align : i.map Rₑ = j.map R)
    {Ω Q F : M.Domain} (cart : M.IsCartesianProduct I Q w Ω) (words : Fseq_space_d I w Q F)
    {T : s.model.Domain} (tree : Tree_d (s.j.map F) T)
    (read : ∀ x, E.mem x X ↔ StageProjectionUnion s (s.j.map Q) (s.j.map F) T x) :
    ∃ Y D, Tree_d (k.map F) Y ∧ j.map Y = i.map (s.i.map T) ∧
      N.MemberSubset D R ∧ j.map D = i.map X ∧
      ∀ y, Fn0_d (k.map w) (k.map w) y →
        (Tp_projection_d IN (k.map w) (k.map w) (k.map Q) (k.map F) Y y ↔ N.mem y D) := by
  have reach (x) (h : StandardRStar Z w δ P U G x) : V.mem (i.map x) (j.map R) :=
    align ▸ i.mem.mpr ((star x).mpr h)
  obtain ⟨Y,treeN,eq⟩ := bounded_tree_return C hi g eg ZN ZV k i j square real dc hw card s reach tree
  obtain ⟨D,answers⟩ := tp_payoff_l ZN (k.map w) (k.map w) (k.map Q) (k.map F) Y R
  have cn := image_product_l (hEN:=ZN.1) (hPN:=KP.exists_pair (ZF.modelsKP ZN)) k.map k.inj k.full cart
  have fn := image_fseq_l Z ZN k.map k.inj k.full hw real.1 words
  have we := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZE) hw
  have ce := image_product_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE)) e.map e.inj e.full cart
  have fe := image_fseq_l Z ZE e.map e.inj e.full hw we words
  have treeE : Tree_d (e.map F) (s.i.map T) := s.square F ▸ image_tree_l s.i.map s.i.inj s.i.full tree
  have edc := ZFC.dc_l IE (preserves_zfc_l (Levy.poset Z hi) C g) we
  have wve := image_omega_kp_l i.map i.inj i.full ZE (ZF.modelsKP ZV) we
  have wvn := image_omega_kp_l j.map j.inj j.full ZN (ZF.modelsKP ZV) real.1
  have law (x : E.Domain) := (read x).trans
    (stage_projection_eq_rstar C hi g eg hw card.1.1 s cart words tree x)
  have matchReal (x : E.Domain) (y : N.Domain)
      (rx : StandardRStar Z w δ P U G x) (ry : N.mem y R) (xy : i.map x = j.map y) :
      E.mem x X ↔ N.mem y D := by
    obtain ⟨t,_,u,fu,rfl⟩ := (standard_after_iff C hi g eg hw card.1.1 s x).mp rx
    have fx : Fn0_d (e.map w) (e.map w) (t.i.map u) := t.square w ▸
      image_fn0_weak_l (ZF.modelsKP (ZFC.models_zf_l t.zfc)) ZE.1 t.i.map t.i.inj t.i.full fu
    have upper :
        Tp_projection_d IE (e.map w) (e.map w) (e.map Q) (e.map F) (s.i.map T) (t.i.map u) ↔
        Tp_projection_d IV (i.map (e.map w)) (i.map (e.map w)) (i.map (e.map Q))
          (i.map (e.map F)) (i.map (s.i.map T)) (i.map (t.i.map u)) :=
      ⟨Tp_projection_d.image_l ZE ZV i.map i.inj i.full ce,
        tp_projection_reflect_l ZE ZV i.map i.inj i.full we wve edc ce fe treeE
          (fn0_function_l (ZF.modelsKP ZE) fx)⟩
    rw [law,and_iff_right rx,answers,and_iff_right ry,upper,square,square,square,← eq,xy]
    exact ⟨tp_projection_reflect_l ZN ZV j.map j.inj j.full real.1 wvn dc cn fn treeN ((real.2 y).mp ry),
      Tp_projection_d.image_l ZN ZV j.map j.inj j.full cn⟩
  refine ⟨Y,D,treeN,eq,fun y hy => ((answers y).mp hy).1,ZV.1.eq_of_same_members _ _ ?_,
    fun y hy => ((answers y).trans (and_iff_right
      ((real.2 y).mpr (fn0_function_l (ZF.modelsKP ZN) hy)))).symm⟩
  intro z
  constructor
  · intro hz
    obtain ⟨y,hy,rfl⟩ := (j.full D z).mp hz
    have ry := ((answers y).mp hy).1
    obtain ⟨x,hx,xy⟩ := (i.full Rₑ _).mp (align.symm ▸ j.mem.mpr ry)
    exact (i.full X _).mpr ⟨x,(matchReal x y ((star x).mp hx) ry xy).mpr hy,xy⟩
  · intro hz
    obtain ⟨x,hx,rfl⟩ := (i.full X z).mp hz
    have rx := ((law x).mp hx).1
    obtain ⟨y,ry,yx⟩ := (j.full R _).mp (reach x rx)
    exact (j.full D _).mpr ⟨y,(matchReal x y rx ry yx.symm).mp hx,yx⟩

#print axioms bounded_tree_return
#print axioms bounded_projection_return
end UltimateL.Intro.WeakCollapse.ProductLevy
