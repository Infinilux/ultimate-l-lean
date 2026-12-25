import UltimateL_WoodinIssue30TailAction
/-!
# Weak homogeneity relative to a literal common initial collapse

For q stronger than the projection of p to the old positions, discard
the initial action of a full witness and splice the prefix of q onto
the witness for compatibility. All old names are fixed pointwise.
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

variable {s t r u v : M.Domain}

variable (L : Levy Z w δ K P R) (hw : M.IsOmega w) (od : M.IsOrdinal δ)
    (small : Levy Z w κ A B S) (card : M.IsCardinal I κ)
    (kd : M.mem κ δ)
include Z L hw od small card kd

theorem fix_old_name (auto : Aut_d M P R P F)
    (fix : ∀ p, M.mem p B → Entry_d M p p F) (old : Name_d M B s) : Nmap_d M F s s := by
  obtain ⟨G,_,edge⟩ := restrict_action Z L hw od small card kd auto
  have ident p q : Entry_d M p q G ↔ M.mem p B ∧ q = p := by
    apply (edge p q).trans
    exact ⟨fun h => ⟨h.1,auto.functional p q p h.2 (fix p h.1)⟩,
      fun ⟨h,e⟩ => ⟨h,e.symm ▸ fix p h⟩⟩
  exact (nmap_restriction_l Z edge old).mpr (nmap_identity_l Z ident old)

theorem tail_move (hp : M.mem p P) (cut : M.IsRestrictionOf I a p A)
    (hq : Below_d M P R P q a) :
    ∃ T s, Aut_d M P R P T ∧ (∀ x, M.mem x B → Entry_d M x x T) ∧
      Entry_d M p s T ∧ ∃ t, Below_d M P R P t s ∧ Entry_d M t q R := by
  have nz {x} (hx : M.mem x P) : x ≠ P := fun e => KP.mem_irrefl_d k P (e ▸ hx)
  obtain ⟨F,u,auto,pu,v,vu,vq⟩ :=
    Levy.weaklyHomogeneous Z L hw od p q hp (nz hp) hq.1 hq.2.1
  obtain ⟨T,aut,fix,edge⟩ := tail_action Z L hw od small card kd auto
  obtain ⟨s,hs,ms⟩ := mix_exists Z L hw hp (auto.domain _ _ pu).2 A
  obtain ⟨t,ht,mt⟩ := mix_exists Z L hw hq.1 vu.1 A
  have aq := ((L.order q a).mp hq.2.2).2.2
  have uv := ((L.order v u).mp vu.2.2).2.2
  have qv := ((L.order v q).mp vq).2.2
  refine ⟨T,s,aut,fix,(edge _ _).mpr ⟨hp,hs,u,pu,ms⟩,t,
    ⟨ht,nz ht,(L.order _ _).mpr ⟨ht,hs,?_⟩⟩,(L.order _ _).mpr ⟨ht,hq.1,?_⟩⟩
  · apply sub_entries Z ((L.conditions s).mp hs).1.1.1.1
    intro i x ix
    apply (mt i x).mpr
    rcases (ms i x).mp ix with ⟨lo,e⟩|⟨hi,e⟩
    · exact .inl ⟨lo,entry_sub aq ((cut.2 i x).mpr ⟨lo,e⟩)⟩
    · exact .inr ⟨hi,entry_sub uv e⟩
  · apply sub_entries Z ((L.conditions q).mp hq.1).1.1.1.1
    intro i x ix
    apply (mt i x).mpr
    by_cases h : M.mem i A
    · exact .inl ⟨h,ix⟩
    · exact .inr ⟨h,entry_sub qv ix⟩

#print axioms fix_old_name
#print axioms tail_move
end UltimateL.Intro.WeakCollapse.Steel66.Symmetric
