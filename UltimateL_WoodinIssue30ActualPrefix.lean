import UltimateL_WoodinIssue30MoveGeneric
/-!
# Exact ordinary prefixes over the original KP model W

A single prefix is admitted and returned without identifying different
ambient generics. Every dense requirement of W is kept when raising it.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open Steel67 FiniteShell Relative
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k


variable {C} {Φ : List Lr_formula} {D : Collapses C w X Y Φ} {R : List Request} {ψ : Rt_form_m 4}
namespace SmallFactor
variable (s : SmallFactor D Λ V b R ψ)


open UltimateL.Sealing
variable (hw : M.IsOmega w) (q : OnStages Φ)
  (t u : s.stages.Stage) (ut : D.left.mem u.height t.height)
local_alias "Lₜ" => s.localGround hw q t
local_alias "zₜ" => ZFC.models_zf_l (s.level_zfc hw q t)
local_alias "iₜ" => kp_pair_l (ZF.modelsKP zₜ)
local_alias "nₜ" => s.levelOmega hw q t
local_alias "Qᵤ" => s.localTower hw q t u ut
local_alias "Gᵤ" => s.localFilter hw q t u
local_alias "eₜ" => s.levelMap hw q t

variable (v : s.stages.Stage) (vt : D.left.mem v.height t.height)
    (uv : D.left.mem u.height v.height)
local_alias "Gᵥ" => s.localFilter hw q t v
local_alias "Fᵤ" => s.slice hw q t u ut
local_alias "Fᵥ" => s.slice hw q t v vt


def Prefix (α P : D.left.Domain) (H : M.Domain) : Prop :=
  D.left.mem α s.stages.l ∧ M.MemberSubset H P.val ∧
    ∃ A S, Standard s.native D.wLeft α A P S ∧
      Generic_d D.left P S P (fun p => M.mem p.val H)

def Front (α P : D.left.Domain) (H : M.Domain) : Prop :=
  s.Prefix α P H ∧ ∃ r : s.stages.Stage, Table D.groundMap P (s.lowFilter r) H

def ReadsReal (D : Collapses C w X Y Φ) (K : D.left.Models KP) (H x : M.Domain) :=
  ∃ A, D.left.IsCartesianProduct (kp_pair_l K) A D.wLeft D.wLeft ∧
    Table D.groundMap A (fun p => M.mem p.val H) x

include ut in
theorem open_prefix {α P : D.left.Domain} {H : M.Domain} (h : s.Prefix α P H)
    (ad : D.left.mem α u.height) :
    ∃ a A B S : Lₜ.Domain, eₜ.map a = α ∧ eₜ.map B = P ∧ Levy zₜ nₜ a A B S ∧
      Generic_d Lₜ B S B (fun p => M.mem p.val H) := by
  have at' : D.left.mem α t.height := (v_ordinal_l (kp_pair_l s.native) t.rank).transitive _ ut _ ad
  have am := (s.ground.mem α t.level).mpr (ZF.v_ordinal_mem_l I Z (t.actual s.ground q).2
    ((s.ground.mem α t.height).mp at'))
  let a : Lₜ.Domain := ⟨α.val,am⟩
  obtain ⟨A,B,S,lev⟩ := levy_exists zₜ nₜ a
  have st := (s.level_rich hw q t).standard (s.level_zfc hw q t) s.native lev
  obtain ⟨_,_,U,R,std,gen⟩ := h
  have eq := (st.unique std).2
  subst P
  refine ⟨a,A,B,S,rfl,rfl,lev,?_⟩
  apply (s.level_rich hw q t).lower (s.level_zfc hw q t) s.native std.poset gen
  intro p r
  rw [lev.order]
  have sub := image_subset_iff_l eₜ.map eₜ.inj eₜ.full (a:=r) (b:=p)
  exact ⟨fun h => ⟨h.1,h.2.1,(std.2.2 _ _).mpr ⟨eₜ.mem.mpr h.1,eₜ.mem.mpr h.2.1,
    sub.mpr h.2.2⟩⟩,fun h => ⟨h.1,h.2.1,sub.mp ((std.2.2 _ _).mp h.2.2).2.2⟩⟩

theorem close_prefix {a A P S : Lₜ.Domain} {H : M.Domain}
    (al : D.left.mem (eₜ.map a) s.stages.l) (lev : Levy zₜ nₜ a A P S)
    (gen : Generic_d Lₜ P S P (fun p => M.mem p.val H)) (sub : M.MemberSubset H P.val) :
    s.Prefix (eₜ.map a) (eₜ.map P) H := by
  have st := (s.level_rich hw q t).standard (s.level_zfc hw q t) s.native lev
  exact ⟨al,sub,eₜ.map A,eₜ.map S,st,(s.level_rich hw q t).up (s.level_zfc hw q t) s.native
    (g:=fun p => M.mem p.val H) (fun x hx => sub _ hx) gen⟩

end SmallFactor
#print axioms SmallFactor.open_prefix
#print axioms SmallFactor.close_prefix
end UltimateL.Intro.WeakCollapse.Steel66
