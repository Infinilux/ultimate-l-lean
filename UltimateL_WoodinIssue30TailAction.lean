import UltimateL_WoodinIssue30TailInverse
/-!
# The internal automorphism that acts only on the tail

The input automorphism F is allowed to permute low coordinates.
The output automorphism T, unlike F, fixes every prefix condition.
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

theorem fix_low (auto : Aut_d M P R P F) (old : M.mem p B) :
    TailGraph (M:=M) A F p p := by
  have hp := ((as_standard Z).mpr small).subset ((as_standard Z).mpr L)
    (od.transitive _ kd) p old
  obtain ⟨q,pq⟩ := auto.total _ hp
  have hq := (prefix_stable Z L hw od small card kd auto pq).mp old
  refine ⟨q,pq,fun i x => ⟨fun ix => .inl ⟨(((small.conditions p).mp old).1.1.2 i x ix).1,ix⟩,?_⟩⟩
  rintro (⟨_,ix⟩|⟨high,ix⟩)
  · exact ix
  · exact (high (((small.conditions q).mp hq).1.1.2 i x ix).1).elim

theorem tail_action (auto : Aut_d M P R P F) :
    ∃ T, Aut_d M P R P T ∧ (∀ p, M.mem p B → Entry_d M p p T) ∧
      ∀ p q, Entry_d M p q T ↔ M.mem p P ∧ M.mem q P ∧ TailGraph (M:=M) A F p q := by
  obtain ⟨G,inv,back⟩ := aut_inverse_l Z auto
  have rev := fun {p q} (hq : M.mem q P) (g : TailGraph (M:=M) A F p q) =>
    TailGraph.reverse Z L hw od small card kd auto back hq g
  have fwd := fun {p q} (hq : M.mem q P) (g : TailGraph (M:=M) A G p q) =>
    TailGraph.reverse Z L hw od small card kd inv (fun a b => (back b a).symm) hq g
  obtainₛ T,rel,edge := ⟪p,q ∈ P | TailGraph(A,F,p,q)⟫ using I
  have nz {x} (hx : M.mem x P) : x ≠ P := fun e => KP.mem_irrefl_d k P (e ▸ hx)
  refine ⟨T,⟨rel.1,?_,?_,?_,?_,?_,?_,?_⟩,?_,edge⟩
  · exact fun _ _ h => ⟨((edge _ _).mp h).1,((edge _ _).mp h).2.1⟩
  · intro p hp
    obtain ⟨q,pq⟩ := auto.total _ hp
    obtain ⟨s,hs,mix⟩ := mix_exists Z L hw hp (auto.domain _ _ pq).2 A
    exact ⟨s,(edge _ _).mpr ⟨hp,hs,q,pq,mix⟩⟩
  · intro q hq
    obtain ⟨p,qp⟩ := inv.total _ hq
    obtain ⟨s,hs,mix⟩ := mix_exists Z L hw hq (inv.domain _ _ qp).2 A
    exact ⟨s,(edge _ _).mpr ⟨hs,hq,fwd hs ⟨p,qp,mix⟩⟩⟩
  · intro p q r pq pr
    obtain ⟨_,hq,g⟩ := (edge _ _).mp pq
    obtain ⟨_,hr,h⟩ := (edge _ _).mp pr
    exact TailGraph.unique Z L auto hq hr g h
  · intro p q r pr qr
    obtain ⟨hp,hr,g⟩ := (edge _ _).mp pr
    obtain ⟨hq,_,h⟩ := (edge _ _).mp qr
    exact TailGraph.unique Z L inv hp hq (rev hr g) (rev hr h)
  · intro p q a b pa qb
    obtain ⟨hp,ha,g⟩ := (edge _ _).mp pa
    obtain ⟨hq,hb,h⟩ := (edge _ _).mp qb
    exact ⟨fun pq => (L.order _ _).mpr ⟨ha,hb,TailGraph.mono Z L auto hb h g
        ((L.order _ _).mp pq).2.2⟩,
      fun ab => (L.order _ _).mpr ⟨hp,hq,TailGraph.mono Z L inv hq (rev hb h) (rev ha g)
        ((L.order _ _).mp ab).2.2⟩⟩
  · intro p q pq
    obtain ⟨hp,hq,_⟩ := (edge _ _).mp pq
    exact iff_of_false (nz hp) (nz hq)
  · intro p old
    have hp := ((as_standard Z).mpr small).subset ((as_standard Z).mpr L)
      (od.transitive _ kd) p old
    exact (edge _ _).mpr ⟨hp,hp,fix_low Z L hw od small card kd auto old⟩

#print axioms tail_action
end UltimateL.Intro.WeakCollapse.Steel66.Symmetric
