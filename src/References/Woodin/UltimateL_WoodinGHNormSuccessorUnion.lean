import UltimateL_WoodinGHNormSuccessorCover
import UltimateL_WoodinGHMarkedMap

/-! The finite union of genuinely internally real-named sets remains so in
the same Jensen successor, as does a singleton of any one of its elements. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1900000
variable {w R f g V U X Y F G : M.Domain}
variable (real : Baire_d J w R) (idx : Kc_index_d J w f g)
set_predicate GhNormUnionNames / ghNormUnionNames_m (w R f g X Y F G q y) in M :=
  ⟪(y ∈ X ∧ ∃ r ∈ R, GhCodePair(w,f,g,r,f,q) ∧ rd_entry0_sat_l(r,y,F)) ∨
    (y ∈ Y ∧ ∃ r ∈ R, GhCodePair(w,f,g,r,g,q) ∧ rd_entry0_sat_l(r,y,G))⟫

include real idx in
theorem gh_norm_successor_union_cover (tv : M.TransitiveSet V) (level : Jh_step_d V U)
    (ru : M.mem R U) (xu : M.mem X U) (yu : M.mem Y U)
    (fu : M.mem F U) (fx : GhNormPartialNames (M:=M) R X F)
    (gu : M.mem G U) (gy : GhNormPartialNames (M:=M) R Y G) :
    ∃ B H, M.mem B U ∧ M.IsUnionOfTwo B X Y ∧ M.mem H U ∧ GhNormPartialNames (M:=M) R B H := by
  let k := ZF.models_kpi_l Z
  have rud := (jh_step_spec_l k level).1
  have tr := jh_step_transitive_l k tv level
  obtain ⟨B,bu,uu⟩ := rud.union_l K xu yu
  have fn {x} (xr : M.mem x R) := fn0_of_function_l K ((real.2 x).mp xr)
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  have gr := (real.2 g).mpr (fn0_function_l K idx.snd)
  obtain ⟨_,_,wu,_⟩ := gh_rud_closed_real_core Z real rud ru
  let φ : Delta0BinarySchema 8 := {
    code := closedₛ ghNormUnionNames_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 1) .newest
    delta0 := deltaₛ .disj
      (.conj (.mem ..) (.existsMem _ (.conj (gh_norm_successor_pair_delta ..) (rd_entry0_delta_l ..))))
      (.conj (.mem ..) (.existsMem _ (.conj (gh_norm_successor_pair_delta ..) (rd_entry0_delta_l ..)))) }
  let ρ : Env M 8 := ⟨fun i=>[w,R,f,g,X,Y,F,G].get i,fun _=>w⟩
  obtain ⟨H,hu,law⟩ := gh_norm_successor_binary Z tv level ru bu φ ρ
    (Fin.cases wu (Fin.cases ru (Fin.cases (tr R ru f fr) (Fin.cases (tr R ru g gr)
      (Fin.cases xu (Fin.cases yu (Fin.cases fu (Fin.cases gu (fun i=>i.elim0)))))))))
  have read {q y} (qr : M.mem q R) (yb : M.mem y B) : Rd_entry_d q y H ↔
      GhNormUnionNames (M:=M) w R f g X Y F G q y := by
    rw [law q y qr yb];simp only [φ,schema_eval];apply ghNormUnionNames_sat_l <;> exact Z.1
  refine ⟨B,H,bu,uu,hu,?_,?_⟩
  · intro y yb
    rcases (uu y).mp yb with yx|yy
    · obtain ⟨r,rr,ry⟩ := fx.1 y yx
      obtain ⟨q,qf⟩ := gh_codePair_exists Z real.1 idx (fn rr) idx.fst
      have qr := (real.2 q).mpr (fn0_function_l K qf.1)
      exact ⟨q,qr,(read qr yb).mpr (.inl ⟨yx,r,rr,qf,ry⟩)⟩
    · obtain ⟨r,rr,ry⟩ := gy.1 y yy
      obtain ⟨q,qg⟩ := gh_codePair_exists Z real.1 idx (fn rr) idx.snd
      have qr := (real.2 q).mpr (fn0_function_l K qg.1)
      exact ⟨q,qr,(read qr yb).mpr (.inr ⟨yy,r,rr,qg,ry⟩)⟩
  · intro q qr a ab b bb qa qb
    apply (gh_norm_obj_eq Z).mpr
    rcases (read qr ab).mp qa with ⟨ax,r,rr,p,ra⟩|⟨ay,r,rr,p,ra⟩ <;>
      rcases (read qr bb).mp qb with ⟨bx,s,sr,h,sb⟩|⟨by',s,sr,h,sb⟩
    · obtain ⟨rfl,_⟩ := gh_codePair_inj Z idx (fn rr) idx.fst (fn sr) idx.fst p h
      exact fx.unique Z rr ax bx ra sb
    · exact False.elim (gh_index_distinct Z real.1 idx (gh_codePair_inj Z idx (fn rr) idx.fst (fn sr) idx.snd p h).2)
    · exact False.elim (gh_index_distinct Z real.1 idx (gh_codePair_inj Z idx (fn sr) idx.fst (fn rr) idx.snd h p).2)
    · obtain ⟨rfl,_⟩ := gh_codePair_inj Z idx (fn rr) idx.snd (fn sr) idx.snd p h
      exact gy.unique Z rr ay by' ra sb

include Z in
theorem gh_norm_successor_single_cover {a r : M.Domain} (tv : M.TransitiveSet V) (step : Jh_step_d V U)
    (au : M.mem a U) (ru : M.mem R U) (rr : M.mem r R) :
    ∃ B H, M.mem B U ∧ (∀ x, M.mem x B ↔ x=a) ∧ M.mem H U ∧ GhNormPartialNames (M:=M) R B H := by
  have rud := (jh_step_spec_l (ZF.models_kpi_l Z) step).1
  have tr := jh_step_transitive_l (ZF.models_kpi_l Z) tv step
  have rU := tr R ru r rr
  obtain ⟨p,pp⟩ := J.total r a
  have pu := rud .opair r a r rU au rU p (rd_opair_value_l Z.1 pp)
  obtain ⟨H,hu,hh⟩ := rud.exists_l K .pair pu pu pu
  obtain ⟨B,bu,bb⟩ := rud.exists_l K .pair au au au
  have law x : M.mem x B ↔ x=a := (bb x).trans ⟨fun h=>h.elim id id,Or.inl⟩
  refine ⟨B,H,bu,law,hu,?_,fun _ _ x xx y yy _ _ => (gh_norm_obj_eq Z).mpr
    (((law x).mp xx).trans ((law y).mp yy).symm)⟩
  intro y yy
  obtain rfl := (law y).mp yy
  exact ⟨r,rr,p,pp,(hh p).mpr (.inl rfl)⟩

#print axioms gh_norm_successor_union_cover
#print axioms gh_norm_successor_single_cover
end UltimateL.Intro.RankMarker
