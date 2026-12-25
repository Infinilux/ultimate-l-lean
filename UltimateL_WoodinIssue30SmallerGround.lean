import UltimateL_WoodinIssue30BoundedReals
/-!
# Steel 6.5: true ZFC grounds strictly below the small top

The entire first collapse need not satisfy ZFC. At a Woodin stage we
can nevertheless use the actual full ZFC forcing library. For every
sentence, its relativization to this particular level is Δ₀ for the
coded uncollapse. No larger inaccessible above the parameters occurs.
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


theorem rank_truth (hw : M.IsOmega w) (f : Lr_map_d k w W P Φ)
    (ht : M.TransitiveSet T) (hu : M.TransitiveSet U)
    (ne : Nonempty {x // M.mem x T}) (nu : Nonempty {x // M.mem x U})
    (e : Rd_entry_d (M:=M) T U P) {n} (φ : Formula 1 n) (cl : φ.FreeClosed)
    (ρ : Env (rt_model_l T ne) n) (η : Env (rt_model_l U nu) n)
    (v : ∀ i, Rd_entry_d (M:=M) (ρ.bound i).val (η.bound i).val P) :
    Formula.satisfies ρ φ ↔ Formula.satisfies η φ := by
  let α : Env M (n+1) := ⟨Fin.cases T (fun i => (ρ.bound i).val),fun _ => T⟩
  let β : Env M (n+1) := ⟨Fin.cases U (fun i => (η.bound i).val),fun _ => U⟩
  let c : Term (n+1) := .bound 0
  let a : Fin n → Term (n+1) := fun i => .bound i.succ
  have d := f.delta_l Z hw _ (lr_rel_closed_l φ cl c a rfl (fun _ => rfl))
    (lr_rel_delta_l ..) α β (Fin.cases e v)
  exact (sc_relative_sat_l ht ne φ cl ρ α c a rfl (fun _ => rfl)).symm.trans
    (d.trans (sc_relative_sat_l hu nu φ cl η β c a rfl (fun _ => rfl)))

theorem rank_zfc (hw : M.IsOmega w) (f : Lr_map_d k w W P Φ)
    (ht : M.TransitiveSet T) (ne : Nonempty {x // M.mem x T})
    (e : Rd_entry_d (M:=M) T U P) (wd : Woodin_d I δ) (rank : V_d I δ U) :
    (rt_model_l T ne).Models ZFC := by
  obtain ⟨w',_,hw',wd,reg,strong,_⟩ := wd
  obtain rfl := hw'.eq_l Z.1 hw
  let nu : Nonempty {x // M.mem x U} := ⟨⟨_,ZF.v_ordinal_mem_l I Z rank wd⟩⟩
  obtain ⟨c,R,model,zfc⟩ := zc_inaccessible_l C hw wd reg strong rank
  have target := zfc.membership_l I Z hw model nu
  refine ⟨rt_model_ext_l Z.1 ht ne,?_⟩
  intro ψ ax
  rw [Structure.satisfiesSentence_iff]
  intro free
  let η : Env (rt_model_l U nu) 0 := ⟨Fin.elim0,fun _ => Classical.choice nu⟩
  have tr := rank_truth (C:=C) hw f ht (v_transitive_l I rank) ne nu e ψ.formula ψ.freeClosed
    ⟨Fin.elim0,free⟩ η (fun i => i.elim0)
  exact tr.mpr ((Structure.satisfiesSentence_iff _ _).mp (target.2 ψ ax) η.free)

#print axioms rank_truth
#print axioms rank_zfc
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

variable (hw : M.IsOmega w) (q : OnStages Φ) (t : s.stages.Stage)
include hw q

theorem has_w : M.mem w t.level.val := by
  obtain ⟨wd,rank⟩ := t.actual s.ground q
  obtain ⟨w',_,hw',dw,_⟩ := wd.1
  obtain rfl := hw'.eq_l Z.1 hw
  have h := ZF.v_ordinal_mem_l I Z rank dw
  have w₀ := (s.ground.mem D.wLeft t.level).mpr
    (show M.mem (s.π D.wLeft) (s.π t.level) from by
      rwa [D.ground.unique_l (s.gp D.wLeft) (D.ground.omega_l Z hw)])
  exact w₀

omit hw q in
theorem transitive_level : M.TransitiveSet t.level.val := by
  intro x xv y yx
  let x' : D.left.Domain := ⟨x,D.ground.trans _ t.level.property _ xv⟩
  let y' : D.left.Domain := ⟨y,D.ground.trans _ x'.property _ yx⟩
  exact v_transitive_l (kp_pair_l s.native) t.rank x' xv y' yx

theorem has_level : Nonempty {x // M.mem x t.level.val} :=
  ⟨⟨w,s.has_w hw q t⟩⟩

noncomputable abbrev localGround (s : SmallFactor D Λ V b R ψ) (hw : M.IsOmega w)
    (q : OnStages Φ) (t : s.stages.Stage) := rt_model_l t.level.val (s.has_level hw q t)

theorem level_zfc : (s.localGround hw q t).Models ZFC := by
  obtain ⟨wd,rank⟩ := t.actual s.ground q
  exact rank_zfc (C:=C) hw D.ground (s.transitive_level t) (s.has_level hw q t)
    (s.gp t.level) wd.1 rank

omit hw in
theorem nested (u : s.stages.Stage) (ut : D.left.mem u.height t.height) :
    M.mem u.level.val t.level.val ∧ M.mem u.Q.val t.level.val := by
  obtain ⟨_,rank⟩ := t.actual s.ground q
  obtain ⟨_,low,all,_⟩ := (q.dense (C:=C) s.ground s.native s.stages.n u.height u.level u.Q).mp
    ⟨u.woodin,u.rank,fun _ h => (u.order.carrier _).mp h,u.order.self_dense⟩
  have lv := ZF.v_mem_l I Z low rank ((s.ground.mem _ _).mp ut)
  have qv := v_subset_mem_l I rank lv
    (show M.MemberSubset (s.π u.Q) (s.π u.level) from fun c h => (all c h).1.1)
  exact ⟨(s.ground.mem _ _).mpr lv,(s.ground.mem _ _).mpr qv⟩

omit hw q in
theorem later : ∃ u : s.stages.Stage, D.left.mem t.height u.height := by
  obtain ⟨d,dl,td,wd,low⟩ := s.stages.cofinal t.height t.below
  obtain ⟨U,Q,R,rk,o,g⟩ := s.stages.below d dl wd
  exact ⟨⟨d,U,Q,R,dl,wd,rk,o,low U rk,g (low U rk)⟩,td⟩

end SmallFactor

#print axioms SmallFactor.level_zfc
#print axioms SmallFactor.nested
end UltimateL.Intro.WeakCollapse.Steel66
