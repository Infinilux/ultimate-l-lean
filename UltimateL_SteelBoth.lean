import UltimateL_SteelRange
import UltimateL_SteelFull
import UltimateL_WellFoundedSealing
import UltimateL_TowerCopy

/-! A common sufficient condition for the two well-founded cases in
HANDOFF.md. The unbounded map for the full tower comes from TowerCopy.
The tree selection statement below is an outstanding hypothesis. -/
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.Maximality UltimateL.Intro UltimateL.CoveringInternal
open UltimateL.Seed
universe u

theorem tower_ordinals {M : Structure.{u}} (C : M.Models ZFC)
    (wf : WellFounded M.mem) {w δ V P U : M.Domain} {J : M.Domain → Prop} {k : Kind}
    (t : Tower (pairs C) k w δ V P U) (g : Generic_d M P U P J)
    (i : FullMap (ft_structure_l (ZFC.models_zf_l C) t.graph g)
      (extension_l M (ZFC.models_zf_l C) P U P J)) :
    ∀ H, (extension_l M (ZFC.models_zf_l C) P U P J).IsOrdinal H →
      ∃ h, i.map h = H := by
  let Z := ZFC.models_zf_l C
  intro H oh
  obtain ⟨b,hb⟩ := g.inhabited
  obtain ⟨e,ck,_,_,old⟩ := check_map_ordinals_l t.order Z g hb
  obtain ⟨x,ox,rfl⟩ := (old H).mp oh
  obtain ⟨p,im⟩ := ft_image_total_l Z t.graph g x
  obtain ⟨l,hl⟩ := (ordinal_comparison C t g wf i ox im).1
  exact ⟨l,((gval_check_map_l t.order Z g hb e ck x (i.map l)).mp hl).symm⟩

/-- The countable-tower-only form of the outstanding range-selection
obligation. This avoids assuming the same selection principle for full
towers, whose reverse inclusion is proved independently in
UltimateL_SteelFullProof.lean. -/
def CountableTowerTreeSelection : Prop :=
  ∀ (c : Context.{u}), WellFounded c.M.mem →
    ∀ (s : Window c)
      (a : CountablePresentation c.C s.order s.generic) (R : c.M.Domain),
      Baire_d (pairs c.C) c.w R →
      ∀ A,
        (extension_l c.M (ZFC.models_zf_l c.C) s.P s.U s.P s.J).MemberSubset
          A (a.i.map (a.j R)) →
        UniversalBaire
          (M := extension_l c.M (ZFC.models_zf_l c.C) s.P s.U s.P s.J)
          (a.i.map (a.j c.w)) (a.i.map (a.j R)) A →
        RangePairs
          (preserves_zfc_l (ct_order_l (ZFC.models_zf_l c.C) s.carrier s.order)
            c.C s.generic)
          a.i (a.j c.w) A

/-- Reduce the well-founded countable Steel inclusion to exactly the
range-selection instances that are used by its proof. -/
theorem countable_steel_of_selection (sel : CountableTowerTreeSelection.{u})
    (c : Context.{u}) (wf : WellFounded c.M.mem) (s : Window c)
    (a : CountablePresentation c.C s.order s.generic) (R Γ : c.M.Domain)
    (real : Baire_d (pairs c.C) c.w R) (good : TopGamma (M := c.M) c.w R Γ) :
    SteelInclusion c.C s.order s.generic a (w := c.w) R Γ := by
  let Z := ZFC.models_zf_l c.C
  obtain ⟨p,hp⟩ := s.generic.inhabited
  let t : Tower (pairs c.C) .countable c.w c.δ s.V s.P s.U :=
    ⟨c.omega,(inaccessible c.C c.sc).2.2,s.rank,s.carrier,s.order,
      ct_order_l Z s.carrier s.order,⟨p,hp⟩⟩
  exact countable_steel_of_range c.C s.order s.generic c.omega s.rank s.carrier a wf
    c.count (tower_ordinals c.C wf t s.generic a.i) real good
    (fun A sub ub => sel c wf s a R real A sub ub)

/-- Select outer witnesses in the unbounded collapse range for
each forcing in the generic ultrapower. No parameter Γ occurs. -/
def TowerTreeSelection : Prop :=
  ∀ (c : Context.{u}), WellFounded c.M.mem →
    ∀ {k : Kind} {V P U : c.M.Domain} {J : c.M.Domain → Prop}
      (t : Tower (pairs c.C) k c.w c.δ V P U)
      (g : Generic_d c.M P U P J),
    let Z := ZFC.models_zf_l c.C
    let D := extension_l c.M Z P U P J
    let N := ft_structure_l Z t.graph g
    ∀ (i : FullMap N D) (w r : N.Domain) (R : c.M.Domain),
      Ft_image_d Z t.graph g c.w w → Ft_image_d Z t.graph g R r →
      Baire_d (pairs c.C) c.w R →
      ∀ A, D.MemberSubset A (i.map r) → UniversalBaire (M := D) (i.map w) (i.map r) A →
        RangePairs (preserves_zfc_l t.order c.C g) i w A

theorem steel_of_selection (sel : TowerTreeSelection.{u}) : WFSteel.{u} := by
  constructor
  · intro c wf s a R Γ real good
    obtain ⟨p,hp⟩ := s.generic.inhabited
    let Z := ZFC.models_zf_l c.C
    let t : Tower (pairs c.C) .countable c.w c.δ s.V s.P s.U :=
      ⟨c.omega,(inaccessible c.C c.sc).2.2,s.rank,s.carrier,s.order,
        ct_order_l Z s.carrier s.order,⟨p,(s.generic.proper p hp).1⟩⟩
    exact countable_steel_of_range c.C s.order s.generic c.omega s.rank s.carrier a wf
      c.count (tower_ordinals c.C wf t s.generic a.i) real good (sel c wf t s.generic a.i _ _ R (a.image c.w) (a.image R) real)
  · intro c wf V P U J order g rank car a R Γ real good
    obtain ⟨p,hp⟩ := g.inhabited
    let Z := ZFC.models_zf_l c.C
    let t : Tower (pairs c.C) .full c.w c.δ V P U :=
      ⟨c.omega,(inaccessible c.C c.sc).2.2,rank,car,order,
        ft_order_l Z car order,⟨p,(g.proper p hp).1⟩⟩
    let N := ft_structure_l Z order g
    let D := extension_l c.M Z P U P J
    let B := rt_model_l (M := N) (a.j V) a.ne
    let CN := ft_models_zfc_l c.C c.omega rank (Ft_carrier_d.refines_l _ car) order g
    let CD := preserves_zfc_l t.order c.C g
    obtain ⟨i⟩ := TowerCopy.exists_map c.C t g c.sc wf c.high
    have wd := RankTransfer.extension_wf Z t.order g wf
    have wn : WellFounded N.mem := Subrelation.wf (fun {_ _} h => i.mem.mpr h)
      (InvImage.wf i.map wd)
    have wb : WellFounded B.mem := InvImage.wf (fun x : B.Domain => x.val) wn
    have restrict (x : B.Domain) (y : D.Domain) :
        D.mem y (i.map x.val) ↔ ∃ z : B.Domain, B.mem z x ∧ i.map z.val = y := by
      refine (i.full _ _).trans ⟨?_,?_⟩
      · rintro ⟨b,hb,rfl⟩
        exact ⟨⟨b,a.trans _ x.property _ hb⟩,hb,rfl⟩
      · rintro ⟨z,hz,rfl⟩
        exact ⟨z.val,hz,rfl⟩
    have eq := RankTransfer.full_unique (ZFC.models_zf_l CD).1 wb a.i.map
      (fun x : B.Domain => i.map x.val) a.i.full restrict
    have el : Elementary a.j := full_elementary c.C order g c.omega rank car a
    have gamma := (topGamma_iff_gamma Z real (theorem32 c.C)).mp good
    obtain ⟨rn,gn⟩ := gamma_elementary Z (ZFC.models_zf_l CN) a.j el real gamma
    obtain ⟨enum,onto⟩ := c.count
    have cnt := extension_countable_l (B := P) (R := U) (z := P) (G := J) Z enum onto
    intro u r x hu hr hx A sub ub
    rw [eq r,hr] at sub
    rw [eq u,eq r,hu,hr] at ub
    rw [eq x,hx]
    have pair := sel c wf t g i _ _ R (a.image c.w) (a.image R) real A sub ub
    exact (mem_iff_local_trees _ i (ZFC.models_zf_l CD).1 rn gn sub).mpr
      (localTrees_of_range CN CD i wn cnt (tower_ordinals c.C wf t g i) rn.1 pair)

#print axioms tower_ordinals
#print axioms steel_of_selection
end UltimateL.Sealing
