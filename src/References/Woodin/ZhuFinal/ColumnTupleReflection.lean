import ColumnTupleHull
import UltimateL_WoodinGHFixedRealCondensation

/-! Finite formula reflection with the exact literal parameter tuple
kept fixed by a real-surjected elementary hull of a true Jensen layer. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.WeakCollapse.OrdinaryMeasures
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 1800000 in
theorem gh_ready_tuple_reflection
    {w R θ A S : M.Domain} (real : Baire_d J w R) (th : Theta J R θ)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (all : ∀ y, La_d S y) {n} (v : Fin n → M.Domain) (vs : ∀ i, M.mem (v i) S)
    (φ : Formula 1 n) (cl : φ.FreeClosed) :
    ∃ β T H, M.mem β θ ∧ Ja_d (M:=M) S β T ∧ M.TransitiveSet T ∧
      M.IsSetFunctionFromTo J H R T ∧ M.IsSetSurjectiveOnto J H R T ∧
      ∃ st : M.mem S T, GhReadyAt (M:=M) S T st ∧
      ∃ vt : ∀ i, M.mem (v i) T,
        (Formula.satisfies (⟨fun i => ⟨v i,vt i⟩,fun _ => ⟨S,st⟩⟩ :
          Env (rt_model_l T ⟨⟨S,st⟩⟩) n) φ ↔
         Formula.satisfies (⟨v,fun _ => S⟩ : Env M n) φ) := by
  obtain ⟨F,fn,onto⟩ := seed_surjected_by_reals Z real ar seed
  obtain ⟨L,G,lr,gf,go⟩ := gh_fixed_adjoin Z real S fn onto
  have sl := (lr S).mpr (.inr rfl)
  have trL : M.TransitiveSet L := by
    intro y yl z zy
    exact (lr z).mpr (.inl (((lr y).mp yl).elim
      (fun ys => seed.transitive y ys z zy) (fun e => e ▸ zy)))
  let test : Lr_formula := ⟨1,ghReady_m .newest,ghReady_m_freeClosed _ rfl⟩
  let tag : Lr_formula := ⟨n,φ,cl⟩
  obtain ⟨α,U,rank,_,lu,ref⟩ := ZF.lr_finite_l J Z [test,tag] L
  have trU := v_transitive_l J rank
  have lU := trU L lu
  obtain ⟨T,H,trT,hf,ho,incl,move⟩ := gh_hull_fix_tuple Z real seed.transitive
    fn onto trU lU trL sl gf go (fun y _ => all y)
  have su := lU S sl
  have st := incl S sl
  let ρ : Env M 1 := ⟨fun _ => S,fun _ => S⟩
  let η : Env (rt_model_l U ⟨⟨S,su⟩⟩) 1 := ⟨fun _ => ⟨S,su⟩,fun _ => ⟨S,su⟩⟩
  let ν : Env (rt_model_l T ⟨⟨S,st⟩⟩) 1 := ⟨fun _ => ⟨S,st⟩,fun _ => ⟨S,st⟩⟩
  have ready : GhReady_d S := ⟨jensen_ready_of_self Z all,all_jensen_values_of_zf Z,gh_has_basis_of_zf Z⟩
  have rr : Lr_reflect_d (M:=M) (ghReady_m .newest) U := ref test (.head _)
  have inside := (rr ρ (fun _ => su)).mp ((ghReady_sat_l Z.1 ρ .newest).mpr ready)
  have localU := (sc_relative_sat_l trU _ (ghReady_m .newest) (ghReady_m_freeClosed _ rfl)
    η (ρ.push U) .newest (fun i => .bound i.succ) rfl
    (fun i => Fin.cases rfl (fun k => k.elim0) i)).mp inside
  have localT := (move (fun _ : Fin 1 => S) (fun _ => sl) _ (ghReady_m_freeClosed _ rfl)).mpr localU
  have good : GhReadyAt (M:=M) S T st := (ghReady_sat_l (rt_model_ext_l Z.1 trT _) ν .newest).mp localT
  obtain ⟨β,_,lev,_,_⟩ := gh_ready_limit Z trT st good
  have cover := partialRealCode_of_surjection Z (fun _ => id) hf ho
  have vL i := (lr (v i)).mpr (.inl (vs i))
  have vu i := lU _ (vL i)
  have vt i := incl _ (vL i)
  let ρ' : Env M n := ⟨v,fun _ => S⟩
  let η' : Env (rt_model_l U ⟨⟨S,su⟩⟩) n := ⟨fun i => ⟨v i,vu i⟩,fun _ => ⟨S,su⟩⟩
  have rφ : Lr_reflect_d (M:=M) φ U := ref tag (.tail _ (.head _))
  have sx := sc_relative_sat_l trU _ φ cl η' (ρ'.push U) .newest (fun i => .bound i.succ)
    rfl (fun _ => rfl)
  exact ⟨β,T,H,partial_level_below_theta Z th seed.transitive lev cover,lev,trT,hf,ho,st,good,vt,
    (move v vL φ cl).trans (sx.symm.trans (rφ ρ' vu).symm)⟩

#print axioms gh_ready_tuple_reflection
end UltimateL.Intro.RankMarker
