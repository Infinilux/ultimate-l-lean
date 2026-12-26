import UltimateL_WoodinGHLimitPreimage
import UltimateL_WoodinRemark44JensenCover

/-! Select a small Jensen level with the two extra first-order properties
needed for the comparison of different real seeds. All three tests are
reflected and condensed together with the same ordinal definition. -/
namespace UltimateL.Intro.Remark44.Bounded
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Intro.RankMarker
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate GhReady_d / ghReady_m (S) in M :=
  ⟪JensenReady_d(S) ∧ AllJensenValues_d(S) ∧ GhHasBasis_d(S)⟫

/-- A single test on the seed in the carrier. The carrier need not model ZF. -/
def GhReadyAt (S Y : M.Domain) (sY : M.mem S Y) : Prop :=
  GhReady_d (M := rt_model_l Y ⟨⟨S,sY⟩⟩) ⟨S,sY⟩

include Z

theorem gh_ready_limit {S Y : M.Domain} (tr : M.TransitiveSet Y)
    (sY : M.mem S Y) (ready : GhReadyAt (M := M) S Y sY) :
    ∃ β, M.IsLimitOrdinal β ∧ Ja_d (M := M) S β Y ∧
      (∀ a, M.mem a β ↔ M.mem a Y ∧ M.IsOrdinal a) ∧ LimitCrossValues_d β Y := by
  obtain ⟨β,lim,ord,lev⟩ := jensen_ready_limit_height Z tr sY ready.1
  exact ⟨β,lim,lev,ord,limit_cross_values_of_native Z lim.1 tr sY
    (fun a ha => ((ord a).mp ha).1) ready.2.1⟩

set_option maxHeartbeats 1400000 in
/-- In the full relative universe, select a nonzero limit below Θ with an
internal surjection and the native tests required for cross-seed comparison.
Both the actual seed and the real survive the hull collapse. -/
theorem gh_select_od_limit_test {ω R A S x θ : M.Domain}
    (real : Baire_d I ω R) (theta : Theta I R θ) (sub : M.MemberSubset A R)
    (seed : Seed (M := M) A R S) (all : ∀ y, La_d S y)
    (xR : M.mem x R) (od : Od_d (M := M) x)
    (ψ : Formula 1 1) (cl : ψ.FreeClosed) :
    ∃ β Y F, M.mem β θ ∧ M.IsLimitOrdinal β ∧ Ja_d (M := M) S β Y ∧
      M.IsSetFunctionFromTo I F R Y ∧ M.IsSetSurjectiveOnto I F R Y ∧
      DefinedOn (M := M) Y x ∧ LimitCrossValues_d β Y ∧
      (∃ sY : M.mem S Y, GhReadyAt (M := M) S Y sY) ∧
      ∃ hx : M.mem x Y,
        (Formula.satisfies (⟨fun _ => ⟨x,hx⟩,fun _ => ⟨x,hx⟩⟩ : Env (rt_model_l Y ⟨⟨x,hx⟩⟩) 1) ψ ↔
          Formula.satisfies (⟨fun _ => x,fun _ => x⟩ : Env M 1) ψ) := by
  obtain ⟨f,fn,onto⟩ := seed_surjected_by_reals Z real sub seed
  have trS := seed.transitive
  have xS : M.mem x S := by
    obtain ⟨p,hp,tc⟩ := seed
    exact trS R (trS p tc.2.1 R ((hp R).mpr (.inr rfl))) x xR
  obtain ⟨q,qx⟩ := (od_code_range_l I Z).mp od
  obtain ⟨D,hD⟩ := KP.exists_pair (ZF.modelsKP Z) S q
  let code : Lr_formula := ⟨2,decode,decode_closed⟩
  let test : Lr_formula := ⟨1,ghReady_m .newest,ghReady_m_freeClosed _ rfl⟩
  let tag : Lr_formula := ⟨1,ψ,cl⟩
  obtain ⟨α,U,v,_,du,ref⟩ := ZF.lr_finite_l I Z [code,test,tag] D
  have trU := v_transitive_l I v
  have sU := trU D du S ((hD S).mpr (.inl rfl))
  have qU := trU D du q ((hD q).mpr (.inr rfl))
  have qα := ZF.v_ordinal_height_l Z v (od_eval_ordinal_l I Z qx) qU
  have df := definedOn_of_uniform_witness Z v (ref code (List.mem_cons_self ..))
    (trU S sU x xS) qα qx
  obtain ⟨Y,F,trY,sY,gF,gO,dfY,transfer,xY,xU,move⟩ := downward_definition_real_surj_at_real Z real trS
    fn onto trU sU xS (fun y _ => all y) df
  let ρ : Env M 1 := ⟨fun _ => S,fun _ => S⟩
  let η : Env (rt_model_l U ⟨⟨S,sU⟩⟩) 1 := ⟨fun _ => ⟨S,sU⟩,fun _ => ⟨S,sU⟩⟩
  let ν : Env (rt_model_l Y ⟨⟨S,sY⟩⟩) 1 := ⟨fun _ => ⟨S,sY⟩,fun _ => ⟨S,sY⟩⟩
  have ready : GhReady_d S :=
    ⟨jensen_ready_of_self Z all,all_jensen_values_of_zf Z,gh_has_basis_of_zf Z⟩
  have rr : Lr_reflect_d (M := M) (ghReady_m .newest) U := ref test (.tail _ (.head _))
  have inside := (rr ρ (fun _ => sU)).mp ((ghReady_sat_l Z.1 ρ .newest).mpr ready)
  have localU := (sc_relative_sat_l trU _ (ghReady_m .newest) (ghReady_m_freeClosed _ rfl)
    η (ρ.push U) .newest (fun i => .bound i.succ) rfl
    (fun i => Fin.cases rfl (fun j => j.elim0) i)).mp inside
  have localY := (transfer (ghReady_m .newest) (ghReady_m_freeClosed _ rfl)).mpr localU
  have good : GhReadyAt (M := M) S Y sY :=
    (ghReady_sat_l (rt_model_ext_l Z.1 trY _) ν .newest).mp localY
  obtain ⟨β,lim,lev,_,cross⟩ := gh_ready_limit Z trY sY good
  have cover := partialRealCode_of_surjection Z (fun _ => id) gF gO
  have rrX : Lr_reflect_d (M := M) ψ U := ref tag (.tail _ (.tail _ (.head _)))
  let ρx : Env M 1 := ⟨fun _ => x,fun _ => x⟩
  let ηx : Env (rt_model_l U ⟨⟨x,xU⟩⟩) 1 := ⟨fun _ => ⟨x,xU⟩,fun _ => ⟨x,xU⟩⟩
  have sx := sc_relative_sat_l trU _ ψ cl ηx (ρx.push U) .newest (fun i => .bound i.succ)
    rfl (fun i => Fin.cases rfl (fun j => j.elim0) i)
  exact ⟨β,Y,F,partial_level_below_theta Z theta trS lev cover,lim,lev,gF,gO,dfY,cross,⟨sY,good⟩,
    xY,(move ψ cl).trans (sx.symm.trans (rrX ρx (fun _ => xU)).symm)⟩

theorem gh_select_od_limit {ω R A S x θ : M.Domain}
    (real : Baire_d I ω R) (theta : Theta I R θ) (sub : M.MemberSubset A R)
    (seed : Seed (M := M) A R S) (all : ∀ y, La_d S y)
    (xR : M.mem x R) (od : Od_d (M := M) x) :
    ∃ β Y F, M.mem β θ ∧ M.IsLimitOrdinal β ∧ Ja_d (M := M) S β Y ∧
      M.IsSetFunctionFromTo I F R Y ∧ M.IsSetSurjectiveOnto I F R Y ∧
      DefinedOn (M := M) Y x ∧ LimitCrossValues_d β Y ∧
      ∃ sY : M.mem S Y, GhReadyAt (M := M) S Y sY := by
  obtain ⟨β,Y,F,lt,lim,lev,fn,onto,df,cross,ready,_⟩ := gh_select_od_limit_test Z
    real theta sub seed all xR od (ghReady_m .newest) (ghReady_m_freeClosed _ rfl)
  exact ⟨β,Y,F,lt,lim,lev,fn,onto,df,cross,ready⟩

#print axioms gh_select_od_limit_test

#print axioms gh_ready_limit
#print axioms gh_select_od_limit
end UltimateL.Intro.Remark44.Bounded
