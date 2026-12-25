import UltimateL_WoodinIssue30CoordinateSize
/-!
# Restriction of an arbitrary automorphism at a cardinal height

Setwise invariance suffices for the canonical name for *all* reals of
the corresponding initial extension. Individual names are not fixed.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66.Symmetric
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable {w δ K P R F i j x y p q a b d c κ A B S : M.Domain}


include Z

theorem empty_mem (L : Levy Z w δ K P R) (hw : M.IsOmega w)
    {o : M.Domain} (empty : ∀ x, ¬ M.mem x o) : M.mem o P :=
  (L.conditions _).mpr ⟨ZF.fn_empty_l I Z hw empty,fun _ _ ⟨t,_,h⟩ => (empty t h).elim⟩

theorem fix_empty (L : Levy Z w δ K P R) (hw : M.IsOmega w)
    {o : M.Domain} (empty : ∀ x, ¬ M.mem x o)
    (auto : Aut_d M P R P F) : Entry_d M o o F := by
  obtain ⟨r,orr⟩ := auto.total _ (empty_mem Z L hw empty)
  have eq := Z.1.eq_of_same_members r o (fun d =>
    iff_of_false (mapped_empty Z L auto orr empty d) (empty d))
  subst r
  exact orr

variable (L : Levy Z w δ K P R) (hw : M.IsOmega w) (od : M.IsOrdinal δ)
include L hw od

theorem restrict_action (small : Levy Z w κ A B S) (card : M.IsCardinal I κ)
    (kd : M.mem κ δ) (auto : Aut_d M P R P F) :
    ∃ G, Aut_d M B S B G ∧ ∀ p q, Entry_d M p q G ↔ M.mem p B ∧ Entry_d M p q F := by
  have sub := ((as_standard Z).mpr small).subset ((as_standard Z).mpr L) (od.transitive _ kd)
  have low := fun {p q} (h : Entry_d M p q F) => prefix_stable Z L hw od small card kd auto h
  obtainₛ G,rel,graph := ⟪p, q ∈ B | entry_sat_l(p,q,F)⟫ using I
  have law p q : Entry_d M p q G ↔ M.mem p B ∧ Entry_d M p q F :=
    (graph p q).trans ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(low h.2).mp h.1,h.2⟩⟩
  have nz (p) (hp : M.mem p B) : p ≠ B := by intro e; subst p; exact KP.mem_irrefl_d k B hp
  refine ⟨G,⟨rel.1,?_,?_,?_,?_,?_,?_,?_⟩,law⟩
  · exact fun p q h => ⟨((graph _ _).mp h).1,((graph _ _).mp h).2.1⟩
  · intro p hp
    obtain ⟨q,h⟩ := auto.total _ (sub _ hp)
    exact ⟨q,(law p q).mpr ⟨hp,h⟩⟩
  · intro q hq
    obtain ⟨p,h⟩ := auto.onto _ (sub _ hq)
    exact ⟨p,(law p q).mpr ⟨(low h).mpr hq,h⟩⟩
  · exact fun p q r e e' => auto.functional p q r ((law _ _).mp e).2 ((law _ _).mp e').2
  · exact fun p q r e e' => auto.injective p q r ((law _ _).mp e).2 ((law _ _).mp e').2
  · intro p q a b pa qb
    obtain ⟨hp,ha,pa'⟩ := (graph _ _).mp pa
    obtain ⟨hq,hb,qb'⟩ := (graph _ _).mp qb
    have bridge r t (hr : M.mem r B) (ht : M.mem t B) :
        Entry_d M r t S ↔ Entry_d M r t R :=
      (small.order r t).trans ((and_congr (iff_of_true hr (sub _ hr))
        (and_congr (iff_of_true ht (sub _ ht)) Iff.rfl)).trans (L.order r t).symm)
    exact (bridge p q hp hq).trans ((auto.order _ _ _ _ pa' qb').trans (bridge a b ha hb).symm)
  · intro p q pq
    obtain ⟨hp,hq,_⟩ := (graph _ _).mp pq
    exact iff_of_false (nz _ hp) (nz _ hq)

theorem fix_reals (small : Levy Z w κ A B S) (card : M.IsCardinal I κ)
    (kd : M.mem κ δ) (auto : Aut_d M P R P F) {o r : M.Domain}
    (empty : ∀ x, ¬ M.mem x o) (name : Rn_d I B S o w r) : Nmap_d M F r r := by
  obtain ⟨G,h,law⟩ := restrict_action Z L hw od small card kd auto
  obtain ⟨_,_,_,data⟩ := name
  exact (nmap_restriction_l Z law data.name).mpr
    (data.aut_fixed_l Z h (fix_empty Z small hw empty h))

#print axioms restrict_action
#print axioms fix_reals
end UltimateL.Intro.WeakCollapse.Steel66.Symmetric
