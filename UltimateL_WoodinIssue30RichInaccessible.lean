import UltimateL_WoodinIssue30CompatibleGeneric
/-!
# Reflection of inaccessibility, with only KP on the outer side

Lower cuts inherit regularity by transferring the actual cofinal graph.
Powers in the cut are full powers by richness.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Steel67
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open FiniteShell
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ θ A U X Y T G δ ε V W P R : M.Domain}

variable {N : Structure.{v}} {Φ : List Lr_formula} {π : N.Domain → M.Domain}

variable {B D L J b t γ η a d f g : M.Domain}

variable {C} {K : N.Models KP} {x y : M.Domain}
local_alias "J₀" => kp_pair_l K

open UltimateL.Sealing
namespace Rich
variable (z : N.Models ZFC) (km : M.Models KP) {e : FullMap N M}
local_alias "kN" => ZF.modelsKP (ZFC.models_zf_l z)
local_alias "iN" => kp_pair_l kN
local_alias "iM" => kp_pair_l km
variable {F A' B' S' w' V' : N.Domain}
include z km


theorem equip (e : FullMap N M) (eq : N.Equinumerous iN A' B') :
    M.Equinumerous iM (e.map A') (e.map B') := by
  obtain ⟨f,inj,onto⟩ := eq
  refine ⟨e.map f,image_injection_l e.map e.inj e.full inj,?_⟩
  intro y hy
  obtain ⟨b,hb,rfl⟩ := (e.full B' y).mp hy
  obtain ⟨a,ha,ab⟩ := onto b hb
  exact ⟨e.map a,e.mem.mpr ha,(link_entry kN km.1 e a b f).mp ab⟩

theorem cofinal (e : FullMap N M) (h : N.IsCofinalOrdinalSequence iN F A' B') :
    M.IsCofinalOrdinalSequence iM (e.map F) (e.map A') (e.map B') := by
  have lim := (image_limit_kp_iff_l e.map e.inj e.full kN km).mp h.1
  have fn' := h.isSetFunctionFromTo
  have fun' := (fn z km e).mp fn'
  have ord := (image_ordinal_kp_iff_l e.map e.inj e.full kN km).mp h.2.1.1.1.1
  have vals : M.IsOrdinalValuedSequence iM (e.map F) (e.map A') :=
    ⟨⟨ord,fun'.1,fun'.2.1⟩,fun _ _ _ edge => lim.1.mem (fun'.output_mem_of_pairMember edge)⟩
  obtain ⟨R,rr,ru⟩ := h.2.2.1.2.2
  have read := image_entries_l e.map e.full fn'.1.1
  refine ⟨lim,⟨vals,?_⟩,⟨lim.1,vals,e.map R,?_,un e ru⟩,
    fun _ _ _ edge => fun'.output_mem_of_pairMember edge⟩
  · intro i hi j hj ij a b ia jb
    obtain ⟨p,x,px,rfl,rfl⟩ := (read i a).mp ia
    obtain ⟨q,y,qy,rfl,rfl⟩ := (read j b).mp jb
    exact e.mem.mpr (h.2.1.2 p (e.mem.mp hi) q (e.mem.mp hj) (e.mem.mp ij) x y px qy)
  · intro y
    constructor
    · intro hy
      obtain ⟨b,hb,rfl⟩ := (e.full R y).mp hy
      obtain ⟨a,ab⟩ := (rr b).mp hb
      exact ⟨e.map a,(link_entry kN km.1 e a b F).mp ab⟩
    · rintro ⟨a,h⟩
      obtain ⟨p,x,px,_,rfl⟩ := (read a y).mp h
      exact e.mem.mpr ((rr x).mpr ⟨p,px⟩)

theorem inaccessible (r : Rich e)
    (reg : M.IsRegularCardinal iM (e.map A')) (strong : M.IsStrongLimitCardinal iM (e.map A')) :
    N.IsRegularCardinal iN A' ∧ N.IsStrongLimitCardinal iN A' := by
  have lim := (image_limit_kp_iff_l e.map e.inj e.full kN km).mpr reg.isLimitOrdinal
  have card : N.IsCardinal iN A' :=
    ⟨lim.1,fun b hb eq => reg.1.2 _ (e.mem.mpr hb) (equip z km e eq)⟩
  refine ⟨⟨card,lim.hasCofinalOrdinalSequence_self (ZFC.models_zf_l z) iN,?_⟩,⟨card,?_⟩⟩
  · rintro b ⟨f,cf⟩
    exact (reg.2.2 (e.map b) ⟨e.map f,cofinal z km e cf⟩).imp (fun h => e.inj h) (fun h => e.mem.mp h)
  · intro a ha P pow
    have power : M.IsPowerSetOf (e.map P) (e.map a) := by
      intro y
      constructor
      · intro hy t ht
        obtain ⟨b,hb,rfl⟩ := (e.full P y).mp hy
        obtain ⟨x,hx,rfl⟩ := (e.full b t).mp ht
        exact e.mem.mpr ((pow b).mp hb x hx)
      · intro sub
        obtain ⟨b,rfl⟩ := r a y sub
        exact e.mem.mpr ((pow b).mpr (fun t ht => e.mem.mp (sub _ (e.mem.mpr ht))))
    obtain ⟨le,ne⟩ := strong.2 _ (e.mem.mpr ha) _ power
    exact ⟨(r.aleph z km).mpr le,fun h => ne (equip z km e h)⟩

end Rich
#print axioms Rich.inaccessible
end UltimateL.Intro.WeakCollapse.Steel66
