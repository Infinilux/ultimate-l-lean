import UltimateL_WoodinIssue30ReturnTable
import YesMetaZFC.SetTheory.Ord.Code.Parity
/-!
# One exact successor step for ordinary Col(ω,<λ)

The front filter and its upper successor are ambient sets, not merely
extension elements. All lower tower tables have simultaneous readings
on that one new prefix. The next height belongs to the next tower cut.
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
variable {α K₀ U₀ : M.Domain}

theorem levy_bound (C : M.Models ZFC) (wd : M.mem w δ)
    (lim : M.IsLimitOrdinal δ) (rank : V_d I δ V) (ad : M.mem α δ)
    (levy : Levy Z w α K₀ P U₀) : M.mem P V := by
  have av := ZF.v_ordinal_mem_l I Z rank ad
  have kv := ZF.v_product_mem_l I Z rank lim av (ZF.v_ordinal_mem_l I Z rank wd) levy.positions
  obtain ⟨D,dv,prod⟩ := KP.v_product_exists_l k rank lim kv av
  obtainₛ L,pow := ⟪𝒫(D)⟫
  apply v_subset_mem_l I rank (v_power_mem_l I rank lim dv pow)
  intro p hp
  have fun' := ((levy.conditions p).mp hp).1.1
  apply (pow p).mpr
  intro t ht
  obtain ⟨a,b,ab⟩ := fun'.1.1 t ht
  obtain ⟨ha,hb⟩ := fun'.2 a b ⟨t,ab,ht⟩
  exact (prod t).mpr ⟨a,ha,b,hb,ab⟩

end UltimateL.Intro.WeakCollapse.Steel66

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

local_alias "κ₀" => s.localHeight hw q t u ut
local_alias "κ₁" => s.localHeight hw q t v vt

include uv in
theorem ordinary_step {α Ka Pa Ua : Lₜ.Domain} {H : M.Domain}
    (ad : Lₜ.mem α κ₀) (base : Levy zₜ nₜ α Ka Pa Ua)
    (gen : Generic_d Lₜ Pa Ua Pa (fun p => M.mem p.val H)) (sub : M.MemberSubset H Pa.val)
    (read : Table D.groundMap (eₜ.map Pa) (s.lowFilter u) H) :
    ∃ (β Kb Pb Ub : Lₜ.Domain) (H' : M.Domain),
      Lₜ.SuccessorOf β κ₀ ∧ Lₜ.mem β κ₁ ∧ Levy zₜ nₜ β Kb Pb Ub ∧
      M.MemberSubset H' Pb.val ∧ Generic_d Lₜ Pb Ub Pb (fun p => M.mem p.val H') ∧
      (∀ p, M.mem p H ↔ M.mem p Pa.val ∧ M.mem p H') ∧
      Table D.groundMap (eₜ.map Pb) (s.lowFilter v) H' ∧
      ∀ (A : Lₜ.Domain) (x : M.Domain), M.MemberSubset x A.val →
        Table D.groundMap (eₜ.map A) (s.lowFilter u) x →
          Table D.groundMap (eₜ.map A) (fun p => M.mem p.val H') x := by
  obtain ⟨β,succ⟩ := KP.exists_successor (ZF.modelsKP zₜ) κ₀
  have bv := oc_succ_in_lim_l (ZF.modelsKP zₜ) Fᵥ.limit (show Lₜ.mem κ₀ κ₁ from uv) succ
  obtain ⟨Kb,Pb,Ub,high⟩ := levy_exists zₜ nₜ β
  have card := (s.tower_size hw q t u ut).1
  have bound := levy_bound (s.level_zfc hw q t) Fᵤ.low Fᵤ.limit Fᵤ.rank ad base
  have step := s.actual_absorption hw q t u ut v vt uv bound (Levy.poset zₜ base) gen sub read
  obtain ⟨g,live,gg,same,f,gr⟩ := Fᵤ.whole_interval Fᵥ base high gen card
    (Fᵤ.limit.1.mem ad) (Fᵥ.limit.1.mem bv) succ (Fᵤ.limit.1.transitive α ad) step
  obtain ⟨H',sub',read',eq⟩ := s.trace_filter hw q t v vt
    (A:=Pb) (fun _ h => (gg.proper _ h).1) live
  have E : g = (fun p : Lₜ.Domain => M.mem p.val H') := funext fun p => propext (eq p)
  subst g
  refine ⟨β,Kb,Pb,Ub,H',succ,bv,high,sub',gg,?_,read',
    fun _ _ hs hr => s.import_tables hw q t u ut sub' (Levy.poset zₜ high) gg f gr hs hr⟩
  intro p
  by_cases hp : M.mem p Pa.val
  · exact same ⟨p,s.transitive_level t _ Pa.property _ hp⟩
  · exact iff_of_false (fun h => hp (sub p h)) (fun h => hp h.1)

end SmallFactor
#print axioms SmallFactor.ordinary_step
end UltimateL.Intro.WeakCollapse.Steel66
