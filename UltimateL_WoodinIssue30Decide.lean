import UltimateL_WoodinIssue30Position
import UltimateL_WoodinIssue30FixedUnique

/-!
# Issue 30: existence of an actual least position inside the extension

One successful code suffices. Even if the ambient ordinals are
externally ill-founded, the earlier successful positions form an
internal subset of the given ordinal; minimize that subset internally.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


variable (mark : UnarySchema 3) (addr : UnarySchema 2)
attribute [local simp] ghDigitTrace_m_freeClosed

include Z in
theorem issue30_least_position {S G R U x f g α D : M.Domain}
    (ord : M.IsOrdinal α) (du : M.mem D U)
    (code : Issue30Position mark addr S G R α D)
    (yes : GhFixedGoal (M:=M) x f g D R) :
    ∃ ξ B, M.IsOrdinal ξ ∧
      Issue30Win (issue30PositionSchema mark addr) S G R U x f g ξ B := by
  obtainₛ T, earlier := ⟪u ∈ α | ∃ A ∈ U, Issue30Position[mark,addr] (S,G,R,u,A) ∧
    ghDigitTrace_sat_l(A,R,x,f,g)⟫
  by_cases ne : ∃ u, M.mem u T
  · obtain ⟨ξ,hξ,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ne
    obtain ⟨lt,B,bu,pos,hit⟩ := (earlier ξ).mp hξ
    refine ⟨ξ,B,ord.mem lt,(issue30Position_win mark addr Z.1).mpr
      ⟨bu,pos,hit,?_⟩⟩
    intro η small J ju chart pass
    exact least η ((earlier η).mpr ⟨ord.transitive ξ lt η small,J,ju,chart,pass⟩) small
  · refine ⟨α,D,ord,(issue30Position_win mark addr Z.1).mpr ⟨du,code,yes,?_⟩⟩
    intro η small J ju chart pass
    exact ne ⟨η,(earlier η).mpr ⟨small,J,ju,chart,pass⟩⟩

def Issue30Canonical {n : Nat} (P p : M.Domain) (a t : Env M n) (τ : M.Domain) : Prop :=
  Name_d M P τ ∧ (∀ s d, Entry_d M s d τ ↔ M.mem d P ∧ Check_d M p d s) ∧
    ∀ i, Check_d M p (a.bound i) (t.bound i)

include Z in
theorem issue30_names {n : Nat} (a : Env M n) {P p : M.Domain}
    (hp : M.mem p P) : ∃ t τ, Issue30Canonical P p a t τ := by
  obtain ⟨τ,nτ,law⟩ := generic_name_l Z hp
  obtain ⟨t,ck,_⟩ := check_env_l Z hp a.bound
  exact ⟨t,τ,nτ,law,ck⟩

include Z in
theorem issue30_names_typed {n : Nat} {a t : Env M n} {P p τ : M.Domain}
    (hp : M.mem p P) (names : Issue30Canonical P p a t τ) :
    ∀ i, Name_d M P ((t.push τ).bound i) :=
  Fin.cases names.1 (fun i => check_name_l M (check_range_l M Z) hp (names.2.2 i))

theorem issue30_names_value {n : Nat} {a t : Env M n} {P V p τ : M.Domain}
    (names : Issue30Canonical P p a t τ)
    (O : Cond_order_d M P V P) {G : M.Domain → Prop} (gen : Generic_d M P V P G) (gp : G p) :
    let E := extension_l M Z P V P G
    ∀ k : M.Domain → E.Domain, (∀ d, Gval_d M P V P G d (k d)) →
    ∀ H : E.Domain, (∀ y, E.mem y H ↔ ∃ d, G d ∧ k d = y) →
      ∀ i, Qval_d M P V P G ((t.push τ).bound i) (((image_env_l k a).push H).bound i) := by
  intro E k kg H read
  obtain ⟨j,jc,_,_⟩ := check_map_l O Z gen gp
  have eq : j = k := funext fun d => (gval_check_map_l O Z gen gp j jc d _).mp (kg d)
  subst j
  refine Fin.cases ?_ (fun i => jc _ _ (names.2.2 i))
  obtain ⟨v,hv⟩ := name_value_l (R:=V) (z:=P) (U:=G) names.1
  have same : v = H := by
    apply (preserves_zf_l O Z gen).1.eq_of_same_members
    intro y
    apply (qval_mem_l (y:=y) O Z gen hv).trans
    apply Iff.trans _ (read y).symm
    constructor
    · rintro ⟨d,q,edge,gq,vq⟩
      exact ⟨q,gq,qval_unique_l (jc q d ((names.2.1 d q).mp edge).2) vq⟩
    · rintro ⟨q,gq,rfl⟩
      obtain ⟨d,cd,_,_⟩ := zf_check_l M Z (gen.proper p gp).1 q
      exact ⟨d,q,(names.2.1 d q).mpr ⟨(gen.proper q gq).1,cd⟩,gq,jc _ _ cd⟩
  subst v
  exact hv

include Z in
/-- Rebase the checked tuple and the generic-filter name to the
same stronger condition. The old forcing judgment is evaluated in
each such generic, not moved into the originally chosen filter. -/
theorem issue30_rebase {n : Nat} (φ : UnarySchema n) {a s t : Env M n}
    {P V p b q τ ν : M.Domain}
    (O : Cond_order_d M P V P) (count : ∃ e : Nat → M.Domain, Function.Surjective e)
    (old : Issue30Canonical P p a s τ) (new : Issue30Canonical P q a t ν)
    (hp : M.mem p P) (hb : M.mem b P) (hq : M.mem q P)
    (qp : Entry_d M q p V) (qb : Entry_d M q b V)
    (hit : Forces_d M P V P φ.code.erase (s.push τ) b) :
    Forces_d M P V P φ.code.erase (t.push ν) q := by
  obtain ⟨e,onto⟩ := count
  apply forces_countable_l O Z e onto _ φ.code.closed _ (issue30_names_typed Z hq new)
    hq (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ hq))
  intro G gen gq η hv
  obtain ⟨k,ck,_,_⟩ := check_map_l O Z gen gq
  have kg x := (gval_check_map_l O Z gen gq k ck x (k x)).mpr rfl
  obtain ⟨H,read,_⟩ := Generic_d.value_set_l Z O gen k kg
  have first := issue30_names_value Z old O gen (gen.upward q p gq hp qp) k kg H read
  have last := issue30_names_value Z new O gen gq k kg H read
  have sat := (forcing_closed_truth_l Z O gen _ φ.code.closed _ _ first).mp
    ⟨b,gen.upward q b gq hb qb,hit⟩
  exact (Formula.closed_env_l _ φ.code.closed (funext fun i => qval_unique_l (last i) (hv i))).mp sat

theorem issue30_decide {n : Nat} (φ : UnarySchema n) (a : Env M n)
    {P V p : M.Domain} (O : Cond_order_d M P V P)
    (count : ∃ e : Nat → M.Domain, Function.Surjective e)
    {G : M.Domain → Prop} (gen : Generic_d M P V P G) (gp : G p)
    (k : M.Domain → (extension_l M Z P V P G).Domain) (kg : ∀ x, Gval_d M P V P G x (k x))
    {H : (extension_l M Z P V P G).Domain}
    (read : ∀ y, (extension_l M Z P V P G).mem y H ↔ ∃ d, G d ∧ k d = y)
    (hit : φ.denote (image_env_l k a) H) :
    ∃ q t ν, G q ∧ Entry_d M q p V ∧ Issue30Canonical P q a t ν ∧
      Forces_d M P V P φ.code.erase (t.push ν) q := by
  obtain ⟨s,τ,old⟩ := issue30_names Z a (gen.proper p gp).1
  have vals := issue30_names_value Z old O gen gp k kg H read
  obtain ⟨b,gb,first⟩ := (forcing_closed_truth_l Z O gen _ φ.code.closed _ _ vals).mpr
    ((UnarySchema.denote_iff φ _ _).mp hit)
  obtain ⟨q,gq,qp,qb⟩ := gen.directed p b gp gb
  obtain ⟨t,ν,new⟩ := issue30_names Z a (gen.proper q gq).1
  exact ⟨q,t,ν,gq,qp,new,issue30_rebase Z φ O count old new
    (gen.proper p gp).1 (gen.proper b gb).1 (gen.proper q gq).1 qp qb first⟩

#print axioms issue30_rebase
#print axioms issue30_decide
#print axioms issue30_names_value
#print axioms issue30_least_position
end UltimateL.Intro.WeakCollapse
