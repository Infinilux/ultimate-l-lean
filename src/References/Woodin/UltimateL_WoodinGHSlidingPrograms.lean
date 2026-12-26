import UltimateL_WoodinGHSlidingRelation
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

variable {f g : M.Domain}
variable {I α ζ V θ ν ξ τ δ : M.Domain}


variable (lim : M.IsLimitOrdinal β) (tr : M.TransitiveSet S) (lev : Ja_d S β X)
    (real : Baire_d J w R) (rx : M.mem R X)


include tr lev real rx in
theorem gh_sliding_clock :
    ∃ l h, M.mem l X ∧ M.mem h X ∧ GhDigits Z w l h := by
  obtain ⟨l,h,clock⟩ := gh_clock_exists Z real.1
  have tu := ja_transitive_l S P₀ tr lev.2
  exact ⟨l,h,tu R rx _ ((real.2 _).mpr clock.turns.left.1),
    tu R rx _ ((real.2 _).mpr clock.turns.right.1),
    clock.turns.left.1,clock.turns.right.1,clock.left_read,clock.right_read⟩

include lim tr lev real rx in
set_option maxHeartbeats 1800000 in
theorem gh_sliding_responses :
    ∃ P, M.mem P X ∧ GhResponses (M:=M) w R P := by
  have tu := ja_transitive_l S P₀ tr lev.2
  have rud := plain_jensen_limit_rud Z lim lev
  obtain ⟨_,_,wx,_⟩ := gh_rud_closed_real_core Z real rud rx
  obtain ⟨f,g,idx⟩ := kc_index_exists_l Z real.1
  obtain ⟨d,dr,codes⟩ := gh_dense_codes Z real idx
  have fx := tu R rx f ((real.2 f).mpr (fn0_function_l K idx.fst))
  have gx := tu R rx g ((real.2 g).mpr (fn0_function_l K idx.snd))
  have dx := tu R rx d dr
  obtain ⟨Q,qx,prod⟩ := gh_club_product Z rud rx rx
  let φ : Delta0BinarySchema 5 := {
    code := closedₛ ghDenseRun_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest
    delta0 := deltaₛ ghDenseRun_delta .. }
  let ρ : Env M 5 := ⟨fun i => [w,R,f,g,d].get i,fun _ => w⟩
  obtain ⟨P,px,h⟩ := gh_sliding_relation Z lim tr lev φ ρ qx rx
    (Fin.cases wx (Fin.cases rx (Fin.cases fx (Fin.cases gx (Fin.cases dx (fun i => i.elim0))))))
  have read q y : Rd_entry_d q y P ↔ M.mem q Q ∧ M.mem y R ∧
      GhDenseRun w R f g d q y := by
    rw [h]
    simp only [schema_eval,φ,ghDenseRun_sat_l Z.1]
    rfl
  refine ⟨P,px,fun F mf => ?_⟩
  obtain ⟨c,cr,code⟩ := codes F mf
  refine ⟨c,cr,fun x y xr yr => ?_⟩
  constructor
  · rintro ⟨q,cx,qy⟩
    obtain ⟨_,_,_,_,_,_,p,v⟩ := (read q y).mp qy
    obtain ⟨rfl,rfl⟩ := J.injective cx p
    exact (code x y xr yr).mp v
  · intro xy
    obtain ⟨q,cx⟩ := J.total c x
    exact ⟨q,cx,(read q y).mpr ⟨(prod q).mpr ⟨c,cr,x,xr,cx⟩,
      yr,c,cr,x,xr,cx,(code x y xr yr).mpr xy⟩⟩


include lim tr lev real rx in
set_option maxHeartbeats 1800000 in
theorem gh_sliding_program_rows (dx : M.mem D X) (ex : M.mem E X) :
    ∃ U, M.mem U X ∧ GhProgramRows (M:=M) R D E U := by
  have tu := ja_transitive_l S P₀ tr lev.2
  have rud := plain_jensen_limit_rud Z lim lev
  obtain ⟨_,_,wx,_⟩ := gh_rud_closed_real_core Z real rud rx
  obtain ⟨f,g,idx⟩ := kc_index_exists_l Z real.1
  have fx := tu R rx f ((real.2 f).mpr (fn0_function_l K idx.fst))
  have gx := tu R rx g ((real.2 g).mpr (fn0_function_l K idx.snd))
  obtain ⟨z,empty,zw⟩ := real.1.1.1
  have zx := tu w wx z zw
  let φ : Delta0BinarySchema 7 := {
    code := closedₛ ghPackedPath_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 1) .newest
    delta0 := deltaₛ ghPackedPath_delta .. }
  let ρ : Env M 7 := ⟨fun i => [w,R,f,g,z,D,E].get i,fun _ => w⟩
  obtain ⟨U,ux,h⟩ := gh_sliding_relation Z lim tr lev φ ρ rx rx
    (Fin.cases wx (Fin.cases rx (Fin.cases fx (Fin.cases gx (Fin.cases zx (Fin.cases dx (Fin.cases ex (fun i => i.elim0))))))))
  have read p y : Rd_entry_d p y U ↔ M.mem p R ∧ M.mem y R ∧
      GhPackedPath w R f g z D E p y := by
    rw [h]
    simp only [schema_eval,φ,ghPackedPath_sat_l Z.1]
    rfl
  refine ⟨U,ux,fun p y pr yr => ?_⟩
  rw [read,and_iff_right pr,and_iff_right yr,gh_packed_path Z real idx empty zw pr]
  exact or_congr Iff.rfl (exists_congr fun q => and_congr_right fun qr =>
    and_congr_right fun _ => ((read q y).trans
      ((and_iff_right qr).trans (and_iff_right yr))).symm)


#print axioms gh_sliding_clock
#print axioms gh_sliding_responses
#print axioms gh_sliding_program_rows
end UltimateL.Intro.RankMarker
