import UltimateL_WoodinNativeLevyRead
import UltimateL_WoodinTailDensity
import UltimateL_WoodinWilsonOldSection

/-! The actual tail needed in the lifted sign argument comes from the
specified raised filter itself, and is internally below δ after forcing
with its own true initial segment. No independently chosen compatible
generic or unspecified isomorphism is supplied. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryTailProof
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {A : Structure.{u}} {M : Structure.{v}} (C : A.Models ZFC) (Z : M.Models ZF) (k : FullMap A M)
local_alias "W" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP W)
variable {w δ α β K₀ P₀ U₀ K P U : A.Domain} {G : M.Domain → Prop}
local_alias "H" => (fun p => A.mem p P₀ ∧ G (k.map p))
local_alias "N" => extension_l A W P₀ U₀ P₀ H
variable (h : Generic_d A P₀ U₀ P₀ H) (p : FullMap A N)
variable (pg : ∀ x, Gval_d A P₀ U₀ P₀ H x (p.map x))

include pg in
theorem bounded_native_tail
    (hw : A.IsOmega w) (wd : A.mem w δ) (bd : A.mem β δ) (oa : A.IsOrdinal α) (ab : A.MemberSubset α β)
    (lo : Levy Z (k.map w) (k.map α) (k.map K₀) (k.map P₀) (k.map U₀))
    (hi : Levy Z (k.map w) (k.map β) (k.map K) (k.map P) (k.map U))
    (g : Generic_d M (k.map P) (k.map U) (k.map P) G)
    (card : A.IsCardinal I δ) :
    let ZN := preserves_zf_l (Levy.poset W (ordinary_levy_read_down W Z k hw lo)) W h
    let E := extension_l A W P U P (G ∘ k.map)
    ∃ B S, ∃ _tail : OrdinaryTail K₀ P B S, N.CardinalLess (kp_pair_l (ZF.modelsKP ZN)) (p.map B) (p.map δ) ∧
      ∃ T : N.Domain → Prop, ∃ _gt : Generic_d N (p.map B) (p.map S) (p.map B) T,
        let L := extension_l N ZN (p.map B) (p.map S) (p.map B) T
        Miso_over_d E L (Gval_d A P U P (G ∘ k.map)) (fun z => Gval_d N (p.map B) (p.map S) (p.map B) T (p.map z)) ∧
        ∃ l : FullMap N E, (∀ x τ, Qval_d A P₀ U₀ P₀ H τ x → Qval_d A P U P (G ∘ k.map) τ (l.map x)) ∧
          Miso_over_d E L (fun x y => l.map x = y) (Gval_d N (p.map B) (p.map S) (p.map B) T) := by
  intro ZN E
  have l := ordinary_levy_read_down W Z k hw lo
  have r := ordinary_levy_read_down W Z k hw hi
  have natG := g.ground_pull_l (ZF.modelsKP W) Z.1 k.map k.inj k.full
  obtain ⟨B,S,tail,T,gt,iso,links⟩ := split_checked_tail C l r natG h p pg hw oa ab
  obtain ⟨ν,nd,inf,βν,_⟩ := ZF.common_cardinal_l I W card.1 wd bd wd
  have kb := ZF.infinite_product_l I W hw inf βν inf.2 r.positions
  obtain ⟨X,prod⟩ := ZF.exists_cartesianProduct W I K β
  have xb := ZF.infinite_product_l I W hw inf kb βν prod
  have small {V : A.Domain} (sub : A.MemberSubset V P) : A.CardinalLessOrEqual I V ν := by
    apply YesMetaZFC.SetTheory.Pmax.Prep.finite_subsets_card_le_l I W hw inf xb
    intro q hq
    have fn := ((r.conditions q).mp (sub q hq)).1
    refine ⟨fun z hz => ?_,fn.2⟩
    obtain ⟨a,b,en⟩ := fn.1.1.1 z hz
    have ab := fn.1.2 a b ⟨z,en,hz⟩
    exact (prod z).mpr ⟨a,ab.1,b,ab.2,en⟩
  obtain ⟨_,emb,edge⟩ := Levy.CheckedRows.initial_embedding C l r oa ab hw
  have lSm := small (fun q (hq : A.mem q P₀) => (emb.domain q q ((edge q q).mpr ⟨hq,rfl⟩)).2.2.1)
  have tSm := small (fun q (hq : A.mem q B) => ((tail.conditions q).mp hq).1)
  have sz := checked_tail_size_below C (Levy.poset W l) h p pg hw wd card nd nd lSm tSm
  exact ⟨B,S,tail,sz,T,gt,iso,links⟩

#print axioms bounded_native_tail
end UltimateL.Intro.WeakCollapse.OrdinaryTailProof
