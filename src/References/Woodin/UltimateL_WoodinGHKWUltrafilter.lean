import UltimateL_WoodinGHKWCone

/-! The OD(Y), countably complete Martin ultrafilter on the actual
Koellner–Woodin Y-degrees. Both binary and countable directedness
are witnessed by internal real codes. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2100000

include Z in
theorem gh_kw_pair_bound {w R c d : M.Domain} (real : Baire_d J w R)
    (Y : M.Domain) (cr : M.mem c R) (dr : M.mem d R) :
    ∃ a, M.mem a R ∧ GhKWBelow Y a c ∧ GhKWBelow Y a d := by
  obtain ⟨N,np,no⟩ := gh_pairing_od Z real
  obtain ⟨P,_,po⟩ := gh_od_responses Z real
  obtain ⟨o,zero,ow⟩ := real.1.1.1
  obtain ⟨a,ar,all⟩ := gh_pair_base Z (P:=P) real np zero ow cr dr
  obtain ⟨X,t⟩ := gh_kw_trace_exists Z Y R a
  obtain ⟨p,px⟩ := J.total Y a
  obtain ⟨cx,dx⟩ := all X (gh_kw_trace_closed Z real zero ow no po px t)
    ((t a).mpr ⟨ar,gh_kw_below_refl Z _ _⟩)
  exact ⟨a,ar,((t c).mp cx).2,((t d).mp dx).2⟩

include Z in
theorem gh_kw_sequence_bound {w R F : M.Domain} (real : Baire_d J w R)
    (Y : M.Domain) (fn : Fn0_d w R F) :
    ∃ a, M.mem a R ∧ ∀ i c, Rd_entry_d i c F → GhKWBelow Y a c := by
  obtain ⟨N,np,no⟩ := gh_pairing_od Z real
  obtain ⟨P,_,po⟩ := gh_od_responses Z real
  obtain ⟨o,zero,ow⟩ := real.1.1.1
  obtain ⟨a,ar,all⟩ := gh_pack_sequence Z (P:=P) (o:=o) real np fn
  obtain ⟨X,t⟩ := gh_kw_trace_exists Z Y R a
  obtain ⟨p,px⟩ := J.total Y a
  have hit := all X (gh_kw_trace_closed Z real zero ow no po px t) ((t a).mpr ⟨ar,gh_kw_below_refl Z _ _⟩)
  exact ⟨a,ar,fun i c ic => ((t c).mp (hit i c ic)).2⟩

include Z in
theorem gh_kw_maximal {w R Y D U : M.Domain} (real : Baire_d J w R) (ad : AD_d J)
    (dom : GhKWDegrees Y R D) (law : GhKWMartin Y R D U) : Maximal_d (ℳ:=M) D U := by
  have filt : IsFilter_d (ℳ:=M) D U := by
    refine ⟨fun A h => ((law A).mp h).1,?_,?_,?_⟩
    · obtain ⟨a,ar,_⟩ := gh_kw_dichotomy Z real ad Y D
      exact (law D).mpr ⟨fun _ h => h,a,ar,fun x xr _ d h => (dom d).mpr ⟨x,xr,h⟩⟩
    · intro A B au ab bd
      obtain ⟨_,c,cr,base⟩ := (law A).mp au
      exact (law B).mpr ⟨bd,c,cr,fun x xr xc d h => ab d (base x xr xc d h)⟩
    · intro A B au bu
      obtain ⟨l,c,cr,ca⟩ := (law A).mp au
      obtain ⟨_,d,dr,db⟩ := (law B).mp bu
      obtain ⟨a,ar,ac,ae⟩ := gh_kw_pair_bound Z real Y cr dr
      obtainₛ W,r := ⟪x ∈ A | x ∈ B⟫
      refine ⟨W,(law W).mpr ⟨fun x h => l x ((r x).mp h).1,a,ar,?_⟩,
        fun x h => ((r x).mp h).1,fun x h => ((r x).mp h).2⟩
      intro x xr xa v xv
      exact (r v).mpr ⟨ca x xr (gh_kw_below_trans Z xa ac) v xv,
        db x xr (gh_kw_below_trans Z xa ae) v xv⟩
  have proper : Proper_d (ℳ:=M) U := by
    intro A au
    obtain ⟨_,c,cr,h⟩ := (law A).mp au
    obtain ⟨d,lab⟩ := gh_kw_class_exists Z Y R c
    exact ⟨d,h c cr (gh_kw_below_refl Z _ _) d lab⟩
  apply maximal_of_decides_d K filt proper
  intro A B ax diff
  obtain ⟨c,cr,b,verdict⟩ := gh_kw_dichotomy Z real ad Y A
  by_cases yes : b
  · exact .inl ((law A).mpr ⟨ax,c,cr,fun x xr xc d xd => (verdict x xr xc d xd).mpr yes⟩)
  · exact .inr ((law B).mpr ⟨fun x hx => ((diff x).mp hx).1,c,cr,
      fun x xr xc d xd => (diff d).mpr ⟨(dom d).mpr ⟨x,xr,xd⟩,
        fun da => yes ((verdict x xr xc d xd).mp da)⟩⟩)

include Z in
theorem gh_kw_complete {w R Y D U : M.Domain} (real : Baire_d J w R) (dc : Dc_d J w)
    (dom : GhKWDegrees Y R D) (law : GhKWMartin Y R D U) : Cc_d (M:=M) w D U := by
  intro F ff
  obtainₛ W,un := ⟪w ∪ R⟫
  obtainₛ T,_rel,read := ⟪i,c ∈ W | ∃ A, rd_entry0_sat_l(i,A,F) ∧ GhKWBase(Y,R,c,A)⟫ using J
  have total i (iw : M.mem i w) : ∃ c, M.mem c R ∧ Rd_entry_d i c T := by
    obtain ⟨A,au,ia⟩ := ff.2.1 i iw
    obtain ⟨_,c,cr,base⟩ := (law A).mp au
    exact ⟨c,cr,(read i c).mpr ⟨(un i).mpr (.inl iw),(un c).mpr (.inr cr),A,ia,base⟩⟩
  obtain ⟨f,fn,pick⟩ := dc_uniformize_l Z real.1 dc total
  obtain ⟨a,ar,all⟩ := gh_kw_sequence_bound Z real Y fn
  obtain ⟨d,lab⟩ := gh_kw_class_exists Z Y R a
  refine ⟨d,(dom d).mpr ⟨a,ar,lab⟩,?_⟩
  intro i A iw ia
  obtain ⟨c,_,ic⟩ := fn.2.1 i iw
  obtain ⟨_,_,B,ib,base⟩ := (read i c).mp (pick i c ic)
  obtain rfl := (fn0_function_l K ff).1.2 i A B ia ib
  exact base a ar (all i c ic) d lab

include Z in
theorem gh_kw_degree_domain_od {R Y D : M.Domain} (ro : Od_d R) (dom : GhKWDegrees Y R D) :
    Ob_d Y D := by
  let φ : UnarySchema 2 := ⟨closedₛ ghKWDegrees_m (.bound 1) (.bound 2) .newest⟩
  let ρ : Env M 2 := ⟨fun j => [Y,R].get j,fun _ => R⟩
  apply ob_closed_l Z Y φ ρ (Fin.cases (ob_parameter_l Z Y) (Fin.cases (ob_of_od_l Z Y ro) (fun j => j.elim0)))
  intro D'
  have rd : φ.denote ρ D' ↔ GhKWDegrees Y R D' := by
    simp only [φ,schema_eval,ghKWDegrees_sat_l Z]
    rfl
  exact rd.trans ⟨fun h => Z.1.eq_of_same_members D' D fun d => (h d).trans (dom d).symm,
    fun eq => eq.symm ▸ dom⟩

include Z in
theorem gh_kw_cone_od {R Y D U : M.Domain} (ro : Od_d R) (dOD : Ob_d Y D)
    (law : GhKWMartin Y R D U) : Ob_d Y U := by
  let φ : UnarySchema 3 := ⟨closedₛ ghKWMartin_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ : Env M 3 := ⟨fun j => [Y,R,D].get j,fun _ => R⟩
  apply ob_closed_l Z Y φ ρ (Fin.cases (ob_parameter_l Z Y) (Fin.cases (ob_of_od_l Z Y ro)
    (Fin.cases dOD (fun j => j.elim0))))
  intro U'
  have rd : φ.denote ρ U' ↔ GhKWMartin Y R D U' := by
    simp only [φ,schema_eval,ghKWMartin_sat_l Z]
    rfl
  exact rd.trans ⟨fun h => Z.1.eq_of_same_members U' U fun A => (h A).trans (law A).symm,
    fun eq => eq.symm ▸ law⟩

include Z in
theorem gh_kw_ultrafilter {w R : M.Domain} (real : Baire_d J w R) (ad : AD_d J)
    (dc : Dc_d J w) (Y : M.Domain) :
    ∃ D U, GhKWDegrees Y R D ∧ GhKWMartin Y R D U ∧
      Ob_d Y D ∧ Ob_d Y U ∧ Maximal_d (ℳ:=M) D U ∧ Cc_d w D U := by
  obtain ⟨D,dom⟩ := gh_kw_degrees_exists Z Y R
  obtain ⟨U,law⟩ := gh_kw_cone_exists Z Y R D
  have ro := gh_baire_od Z real
  have do' := gh_kw_degree_domain_od Z ro dom
  exact ⟨D,U,dom,law,do',gh_kw_cone_od Z ro do' law,gh_kw_maximal Z real ad dom law,
    gh_kw_complete Z real dc dom law⟩

#print axioms gh_kw_maximal
#print axioms gh_kw_complete
#print axioms gh_kw_ultrafilter
end UltimateL.Intro.RankMarker
