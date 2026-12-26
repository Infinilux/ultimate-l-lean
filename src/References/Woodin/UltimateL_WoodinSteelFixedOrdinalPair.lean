import UltimateL_WoodinSteelTagImage
import UltimateL_SteelRecodedComplement

/-! # A fixed pair on one ordinal alphabet from a set of local complements

The positive tree is recoded without changing its projection. Negative
trees are first genuinely tagged and joined, then recoded together
with the positive tree to the same ordinal alphabet. Every identity
below applies to reals newly appearing in a checked outer model.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Measure
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- The ordinal and both trees are chosen before the auxiliary outer
model. In each outer model where a *single* member of the original
family covers all reals together with the fixed positive tree, the
new pair is complementary. No assumption that all individual old
members give complements on this particular probe appears. -/
theorem steel_fixed_ordinal_pair {w Λ Γ X Y G K T old : M.Domain}
    (hw : M.IsOmega w) (ord : M.IsOrdinal Λ)
    (px : M.IsCartesianProduct I X w Λ) (ny : M.IsCartesianProduct I Y w Γ)
    (pwords : Fseq_space_d I w X G) (nwords : Fseq_space_d I w Y K)
    (pos : Tree_d G T) (trees : ∀ S, M.mem S old → Tree_d K S)
    (separate : ∀ S, M.mem S old → ∀ x, Tp_projection_d I w w X G T x → ¬ Tp_projection_d I w w Y K S x) :
    ∃ H B F V W : M.Domain, M.IsOrdinal H ∧ M.IsCartesianProduct I B w H ∧
      Fseq_space_d I w B F ∧ Tree_d F V ∧ Tree_d F W ∧
      ∀ {N : Structure.{v}} (ZN : N.Models ZF) (e : FullMap M N),
        let J := kp_pair_l (ZF.modelsKP ZN)
        (∀ x, Tp_projection_d J (e.map w) (e.map w) (e.map B) (e.map F) (e.map V) x ↔
          Tp_projection_d J (e.map w) (e.map w) (e.map X) (e.map G) (e.map T) x) ∧
        (∀ x, Tp_projection_d J (e.map w) (e.map w) (e.map B) (e.map F) (e.map W) x ↔ ∃ S, M.mem S old ∧
          Tp_projection_d J (e.map w) (e.map w) (e.map Y) (e.map K) (e.map S) x) ∧
        ((∃ S, M.mem S old ∧ ∀ x, Fn0_d (e.map w) (e.map w) x →
          Tp_projection_d J (e.map w) (e.map w) (e.map X) (e.map G) (e.map T) x ∨
          Tp_projection_d J (e.map w) (e.map w) (e.map Y) (e.map K) (e.map S) x) →
        ∀ x, Fn0_d (e.map w) (e.map w) x →
          (Tp_projection_d J (e.map w) (e.map w) (e.map B) (e.map F) (e.map W) x ↔
          ¬ Tp_projection_d J (e.map w) (e.map w) (e.map B) (e.map F) (e.map V) x)) := by
  obtain ⟨P,Y',F',U,_,letters,words,tu,read⟩ := steel_sum_from_old_family.{u,v} Z hw ny nwords trees
  obtain ⟨H,B,F,ineg,ipos,oh,bH,fs,negI,posI⟩ := exists_common_ordinal_alphabet C (P:=P) hw ord
  obtain ⟨f,hf⟩ := exists_coord_inj Z px bH posI
  obtain ⟨g,hg⟩ := exists_coord_inj Z letters bH negI
  obtain ⟨V,treeV,nodesV,_⟩ := recode_tree_of_inj Z hw hf pwords fs pos
  obtain ⟨W,treeW,nodesW,_⟩ := recode_tree_of_inj Z hw hg words fs tu
  refine ⟨H,B,F,V,W,oh,bH,fs,treeV,treeW,?_⟩
  intro N ZN e J
  have wn := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZN) hw
  have plus x := recode_projection_image Z ZN e hw hf pwords fs pos nodesV x
  have minus x := (recode_projection_image Z ZN e hw hg words fs tu nodesW x).trans
    (read ZN e.map e.inj e.full wn x)
  refine ⟨plus,minus,?_⟩
  rintro ⟨D,Do,cover⟩ x fx
  constructor
  · intro hits ht
    obtain ⟨S,So,sx⟩ := (minus x).mp hits
    exact tp_disjoint_image_l Z ZN e.map e.inj e.full hw wn (ZFC.dc_l I C hw) px ny pwords nwords
      pos (trees S So) (separate S So) x ((plus x).mp ht) sx
  · intro no
    exact (minus x).mpr ⟨D,Do,(cover x fx).resolve_left (fun h => no ((plus x).mpr h))⟩

#print axioms steel_fixed_ordinal_pair
end UltimateL.Intro.WeakCollapse
