import UltimateL_CaptureWindows
import UltimateL_PrelimDefinable

namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Stationary
open UltimateL.Prelim

universe u
variable {M : Structure.{u}} {r : M.Domain → M.Domain → Prop}
    {n m k : Nat} {A X Y U x y z ω κ W R G B T D : M.Domain}

variable (Z : M.Models ZF) {θ S F : M.Domain}
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l (ZF.modelsKP Z)
variable (rank : V_d (kp_pair_l (ZF.modelsKP Z)) θ A) (lim : M.IsLimitOrdinal θ)
    (ne : Nonempty {x // M.mem x A})
local notation "N" => rt_model_l A ne
local notation "J" => rt_pair_l (v_transitive_l I rank) ne (And.left Z) (rank_pairs Z rank lim)

include rank in
/-- The standard ω belongs to every elementary trace in a transitive rank
containing it. Minimality is used in the rank itself; it need not model ZF. -/
theorem omega_named (hw : M.IsOmega ω) (oa : M.mem ω A) (e : Elem M r A X) :
    M.mem ω X := by
  let na : Nonempty {x // M.mem x A} := ⟨⟨ω,oa⟩⟩
  let L := rt_model_l A na
  let w : L.Domain := ⟨ω,oa⟩
  let ρ : Env L 0 := ⟨Fin.elim0,fun _ => w⟩
  have tr := v_transitive_l I rank
  have good := rt_omega_l tr na Z.1 w hw
  obtain ⟨x,hx,h⟩ := e.witness (rt_presents na) (Formula.isOmega .newest)
    (by simp -implicitDefEqProofs) ρ (fun i => Fin.elim0 i)
    ⟨w,(Formula.satisfies_isOmega_iff (ρ.push w) .newest).mpr good⟩
  have hxw : L.IsOmega x := (Formula.satisfies_isOmega_iff (ρ.push x) .newest).mp h
  have eq := (rt_model_ext_l Z.1 tr na).eq_of_same_members x w
    (fun y => ⟨hxw.2 _ good.1 y,good.2 _ hxw.1 y⟩)
  rw [eq] at hx
  exact hx

include rank lim in
/-- A named base entails a named space of finite tuples, without assuming
an internal satisfaction predicate in the rank. -/
theorem sequences_named (hw : M.IsOmega ω) (oa : M.mem ω A) (e : Elem M r A X)
    (bx : M.mem B X) (seq : Fseq_space_d I ω B S) : M.mem S X := by
  let na : Nonempty {x // M.mem x A} := ⟨⟨ω,oa⟩⟩
  let L := rt_model_l A na
  have tr := v_transitive_l I rank
  let J' := rt_pair_l tr na Z.1 (rank_pairs Z rank lim)
  have ext := rt_model_ext_l Z.1 tr na
  let b : L.Domain := ⟨B,e.1 _ bx⟩
  let w : L.Domain := ⟨ω,oa⟩
  let s : L.Domain := ⟨S,ZF.v_fseq_mem_l I Z rank lim hw oa b.property seq⟩
  let ρ : Env L 2 := ⟨push w (fun _ => b),fun _ => w⟩
  have ox := omega_named Z rank hw oa e
  have named : ∀ i, M.mem (ρ.bound i).val X := by
    intro i
    refine Fin.cases ox (fun _ => bx) i
  let φ : Formula 1 3 := fseq_space_m (𝒞 := kpair_convention_l) (.bound 1) (.bound 2) .newest
  have read (x : L.Domain) : Formula.satisfies (ρ.push x) φ ↔ Fseq_space_d J' w b x :=
    fseq_space_sat_l J' ext (ρ.push x) (.bound 1) (.bound 2) .newest
  have good : Fseq_space_d J' w b s := by
    intro f
    refine (seq f.val).trans ?_
    constructor
    · rintro ⟨n,hn,funct⟩
      let i : L.Domain := ⟨n,tr _ oa _ hn⟩
      exact ⟨i,hn,(rt_function_from_l tr na Z.1 (KP.exists_pair K)
        (rank_pairs Z rank lim) f i b).mpr funct⟩
    · rintro ⟨i,hi,funct⟩
      exact ⟨i.val,hi,(rt_function_from_l tr na Z.1 (KP.exists_pair K)
        (rank_pairs Z rank lim) f i b).mp funct⟩
  obtain ⟨x,hx,h⟩ := e.witness (rt_presents na) φ (by simp -implicitDefEqProofs [φ])
    ρ named ⟨s,(read s).mpr good⟩
  have eq := ext.eq_of_same_members x s (fun f => ((read x).mp h f).trans (good f).symm)
  rw [eq] at hx
  exact hx

theorem rank_le_iff (a b : (N).Domain) :
    (N).CardinalLessOrEqual J a b ↔ M.CardinalLessOrEqual I a.val b.val := by
  have read := rt_injection_l (v_transitive_l I rank) ne Z.1 (KP.exists_pair K)
    (rank_pairs Z rank lim)
  constructor
  · rintro ⟨f,h⟩
    exact ⟨f.val,(read f a b).mp h⟩
  · rintro ⟨f,h⟩
    let g : (N).Domain := ⟨f,graph_in_rank Z rank lim a.property b.property h.1⟩
    exact ⟨g,(read g a b).mpr h⟩

theorem rank_lt_iff (a b : (N).Domain) :
    (N).CardinalLess J a b ↔ M.CardinalLess I a.val b.val := by
  have read := rt_bijection_l (v_transitive_l I rank) ne Z.1 (KP.exists_pair K)
    (rank_pairs Z rank lim)
  refine and_congr (rank_le_iff Z rank lim ne a b) (not_congr ?_)
  constructor
  · rintro ⟨f,h⟩
    exact ⟨f.val,(read f a b).mp h⟩
  · rintro ⟨f,h⟩
    let g : (N).Domain := ⟨f,graph_in_rank Z rank lim a.property b.property h.1.1⟩
    exact ⟨g,(read g a b).mpr h⟩

theorem rank_small_iff (k : Kind) (w d y : (N).Domain) :
    Small J k w d y ↔ Small I k w.val d.val y.val := by
  cases k
  · exact rank_lt_iff Z rank lim ne y d
  · exact rank_le_iff Z rank lim ne y w

end UltimateL.CaptureModel
