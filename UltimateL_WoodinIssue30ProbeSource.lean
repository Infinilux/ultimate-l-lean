import UltimateL_WoodinIssue30BoundedTerm

/-!
# Issue 30: choose the collapse, the source, and the test name

A single inaccessible θ strictly above κ suffices. Crucially the
parameters of the defining formula are NOT assumed to belong to Vθ.
The external ambient model need not be well-founded or countable.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


/-- π⁻¹(σ) is the only substantive parameter needed on a hull.
The checks of a are used to construct σ in the ground. -/
structure Issue30Probe {n : Nat} (φ : UnarySchema n) (a : Env M n)
    (w κ θ X c R P V b D σ : M.Domain) (ρ : Env M n) : Prop where
  omega : M.IsOmega w
  above : M.mem w θ
  regular : M.IsRegularCardinal I θ
  strong : M.IsStrongLimitCardinal I θ
  rank : V_d I θ X
  source : Smem_d I c X R
  cert : Zc_model_d I w c X R
  wx : M.mem w X
  px : M.mem P X
  vx : M.mem V X
  sx : M.mem σ X
  space : Fseq_space_d I w κ P
  order : Cond_order_d M P V P
  read : ∀ p q, Entry_d M p q V ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset q p
  empty : ∀ x, ¬ M.mem x b
  checked : ∀ t : Term n, Check_d M b (t.eval a) (t.eval ρ)
  code : Issue30Term Z φ ρ w P V b D σ

set_option maxHeartbeats 1700000 in
theorem issue30_make_probe {n : Nat} (φ : UnarySchema n) (a : Env M n)
    {w κ θ : M.Domain} (hw : M.IsOmega w) (wk : M.mem w κ) (kt : M.mem κ θ)
    (reg : M.IsRegularCardinal I θ) (str : M.IsStrongLimitCardinal I θ) :
    ∃ X c R P V b D σ ρ, Issue30Probe C φ a w κ θ X c R P V b D σ ρ := by
  have wt := reg.isCardinal.1.transitive κ kt w wk
  obtain ⟨X,rank⟩ := ZF.v_exists_l I Z reg.isCardinal.1
  obtain ⟨c,R,source,cert⟩ := zc_inaccessible_l C hw wt reg str rank
  have wx := ZF.v_ordinal_mem_l I Z rank wt
  have kx := ZF.v_ordinal_mem_l I Z rank kt
  obtain ⟨P,space⟩ := ZF.fseq_space_exists_l I Z hw κ
  have px := ZF.v_fseq_mem_l I Z rank reg.isLimitOrdinal hw wx kx space
  obtain ⟨V,read,O,rel⟩ := subset_order_l M Z P
  have vx : M.mem V X := v_relation_mem_l I rank reg.isLimitOrdinal px (fun v hv => by
    obtain ⟨p,q,pq⟩ := rel v hv
    obtain ⟨hp,hq,_⟩ := (read p q).mp ⟨v,pq,hv⟩
    exact ⟨p,hp,q,hq,pq⟩)
  obtainₛ b, empty := ⟪∅[M]⟫
  have bw := num_mem_l Z.1 hw (show Num_d 0 b from empty)
  have bp := (space b).mpr ⟨b,bw,ds_empty_fun_l I empty⟩
  have existsCheck (x : M.Domain) : ∃ y, Check_d M b x y := by
    obtain ⟨y,cx,_⟩ := zf_check_l M Z bp x
    exact ⟨y,cx⟩
  let check := fun x => Classical.choose (existsCheck x)
  let ρ : Env M n := ⟨check ∘ a.bound,check ∘ a.free⟩
  have checked : ∀ t : Term n, Check_d M b (t.eval a) (t.eval ρ) := by
    intro t
    cases t with
    | bound i => exact Classical.choose_spec (existsCheck (a.bound i))
    | free i => exact Classical.choose_spec (existsCheck (a.free i))
  obtain ⟨D,σ,_,sx,code⟩ := issue30_bounded_term Z φ ρ (V:=V)
    rank reg.isLimitOrdinal source (ZFC.models_zf_l (cert.native_l I Z hw)) wx px bp
  exact ⟨X,c,R,P,V,b,D,σ,ρ,
    ⟨hw,wt,reg,str,rank,source,cert,wx,px,vx,sx,space,O,read,empty,checked,code⟩⟩

variable {C} {n : Nat} {φ : UnarySchema n} {a ρ : Env M n}
  {w κ θ X c R P V b D σ : M.Domain}

/-- All collapse extensions use exactly the original ground
parameters, and their entire real line is read by this one name. -/
theorem Issue30Probe.truth (h : Issue30Probe C φ a w κ θ X c R P V b D σ ρ)
    {G : M.Domain → Prop} (gen : Generic_d M P V P G)
    (j : M.Domain → (extension_l M Z P V P G).Domain)
    (ground : ∀ d, Gval_d M P V P G d (j d))
    {v y : (extension_l M Z P V P G).Domain}
    (val : Qval_d M P V P G σ v) (real : Fn0_d (j w) (j w) y) :
    (extension_l M Z P V P G).mem y v ↔ φ.denote ⟨j ∘ a.bound,j ∘ a.free⟩ y := by
  obtain ⟨p,hp⟩ := gen.inhabited
  have bp := h.code.2.1
  have gb := gen.upward p b hp bp ((h.read p b).mpr
    ⟨(gen.proper p hp).1,bp,fun x hx => (h.empty x hx).elim⟩)
  obtain ⟨k,kc,_,_⟩ := check_map_l h.order Z gen gb
  have eq : k = j := funext fun d => (gval_check_map_l h.order Z gen gb k kc d (j d)).mp (ground d)
  subst k
  apply issue30_bounded_term_truth Z h.code h.order gen gb _ (ground w) val real
  intro t
  cases t with
  | bound i => exact kc _ _ (h.checked (.bound i))
  | free i => exact kc _ _ (h.checked (.free i))

#print axioms issue30_make_probe
#print axioms Issue30Probe.truth
end UltimateL.Intro.WeakCollapse
