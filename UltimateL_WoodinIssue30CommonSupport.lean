import UltimateL_WoodinIssue30Selected
/-!
# Steel 6.6: every two true supports have a common rank in the same X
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


set_predicate Bounds / bounds_m (Λ U W γ) in M using I,Z.1 :=
  ⟪γ ∈ Λ ∧ ∃ R, v_sat_l(γ,R) ∧ U ⊆ R ∧ W ⊆ R⟫

noncomputable def bounds : UnarySchema 3 :=
  ⟨closedₛ bounds_m (.bound 1) (.bound 2) (.bound 3) .newest⟩

noncomputable def support : UnarySchema 1 :=
  ⟨closedₛ Formula.isUnion .newest (.bound 1)⟩

variable {C}

theorem MapOn.exists_in (map : MapOn X Φ π) {n} (φ : UnarySchema n)
    (q : ∀ r ∈ asks φ, r ∈ Φ) (ρ : Env M n) (inside : ∀ j, M.mem (ρ.bound j) X)
    (z : M.Domain) (zx : M.mem z X) (spec : M.Domain → Prop)
    (rd : ∀ d, φ.denote ρ d ↔ spec d) (wanted : ∃ d, spec d) :
    ∃ d, M.mem d X ∧ spec d := by
  obtain ⟨e,_⟩ := (map.range _).mp zx
  letI : Nonempty N.Domain := ⟨e⟩
  obtain ⟨d,h⟩ := wanted
  obtain ⟨b,bx,hb⟩ := map.query φ q ρ inside ⟨d,(rd d).mpr h⟩
  exact ⟨b,bx,(rd b).mp hb⟩

theorem MapOn.support_mem (map : MapOn X Φ π) (q : ∀ r ∈ asks support, r ∈ Φ)
    (ext : Extensional M) (ax : M.mem a X) (u : M.IsUnionOf U a) : M.mem U X := by
  let ρ : Env M 1 := ⟨fun _ => a,fun _ => a⟩
  obtain ⟨W,wx,hw⟩ := map.exists_in support q ρ (fun _ => ax) a ax
    (fun D => M.IsUnionOf D a) (by
      intro D
      simp only [support,schema_eval,Formula.satisfies_isUnion_iff];rfl) ⟨U,u⟩
  exact (hw.eq ext u) ▸ wx

namespace Prepared
variable (p : Prepared C w Λ V θ H b χ L B X)
include p

theorem common_rank (map : MapOn X Φ π) (q : ∀ r ∈ asks bounds, r ∈ Φ)
    (ux : M.mem U X) (wx : M.mem W X) (uv : M.mem U V) (wv : M.mem W V) :
    ∃ γ R, M.mem γ Λ ∧ M.mem γ X ∧ V_d I γ R ∧ M.mem R V ∧ M.mem R X ∧
      M.MemberSubset U R ∧ M.MemberSubset W R := by
  obtain ⟨D,dv,ud,wd⟩ := v_joint_bound_l I p.rank uv wv
  obtain ⟨δ,P,dl,v,sub⟩ := (ZF.v_unfold_l I Z p.rank D).mp dv
  let ρ : Env M 3 := ⟨fun i => [Λ,U,W].get i,fun _ => w⟩
  have inside : ∀ i, M.mem (ρ.bound i) X :=
    Fin.cases p.lambdaX (Fin.cases ux (Fin.cases wx (fun i => i.elim0)))
  obtain ⟨γ,gx,gl,R,rank,ur,wr⟩ := map.exists_in bounds q ρ inside U ux (Bounds C Λ U W)
    (by intro γ; simp only [bounds,schema_eval,bounds_sat_l C];rfl)
    ⟨δ,dl,P,v,fun z h => sub z (ud z h),fun z h => sub z (wd z h)⟩
  obtain ⟨R',_,v',_,rx,_⟩ := p.supports γ gl gx
  obtain rfl := ZF.v_unique_l I Z v' rank
  exact ⟨γ,R',gl,gx,v',ZF.v_mem_l I Z v' p.rank gl,rx,ur,wr⟩

theorem constant (ax : M.mem a X) (av : M.mem a V) (ux : M.mem U X) :
    ∃ f, M.mem f X ∧ Fn0_d a H f ∧ ∀ z, M.mem z a → Rd_entry_d z U f := by
  obtain ⟨c,R,d,Q,m,sub,el⟩ := p.base.model
  obtain ⟨ub,uh⟩ := (p.trace U).mp ux
  obtain ⟨f,fb,con⟩ := mh_constant_mem_l C p.omega p.base.reg p.base.high p.base.her m sub el
    ((p.trace a).mp ax).1 ub
  have fn := con.function_l uh
  have fh := p.layer.function av (v_transitive_l I p.rank) (fn0_function_l k fn)
  exact ⟨f,(p.trace f).mpr ⟨fb,fh⟩,fn,con.2⟩

end Prepared
#print axioms Prepared.common_rank
#print axioms Prepared.constant
end UltimateL.Intro.WeakCollapse.Steel66
