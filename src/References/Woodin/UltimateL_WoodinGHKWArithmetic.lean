import UltimateL_WoodinGHKWDegrees

/-! Relative HOD real traces contain the already formalized arithmetic
hulls. The join of a degree generator and a real in its trace is another
generator of the *same* HOD degree, with both inputs arithmetically
recoverable. This is the nontrivial direction when lifting arithmetic cones. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2800000

set_predicate GhKWOperationOut / ghKWOperationOut_m (w R N P o i c b v) in M using Z,J,Z.1 :=
  ⟪v ∈ R ∧ GhOperation(w,R,N,P,o,i,c,b,v)⟫

theorem gh_kw_trace_closed {Y a p w R N P o X : M.Domain}
    (real : Baire_d J w R) (zero : ∀ v, ¬ M.mem v o)
    (ow : M.mem o w) (no : Od_d N) (po : Od_d P)
    (pair : KPair_d M p Y a) (trace : GhKWTrace Y R a X) :
    GhClosedReals Z w R N P o X := by
  refine ⟨fun v vX => ((trace v).mp vX).1,?_⟩
  intro i iw c cx b bx v vr op
  have hc := (gh_kw_below_at Z pair).mp ((trace c).mp cx).2
  have hb := (gh_kw_below_at Z pair).mp ((trace b).mp bx).2
  let φ : UnarySchema 8 := ⟨closedₛ ghKWOperationOut_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) .newest⟩
  let ρ : Env M 8 := ⟨fun j => [w,R,N,P,o,i,c,b].get j,fun _ => w⟩
  have og {j} (jw : M.mem j w) := ob_ordinal_l Z p ((real.1.isOrdinal K).mem jw)
  apply (trace v).mpr
  refine ⟨vr,(gh_kw_below_at Z pair).mpr (ob_closed_l Z p φ ρ ?_ ?_)⟩
  · exact Fin.cases (ob_ordinal_l Z p (real.1.isOrdinal K))
      (Fin.cases (ob_of_od_l Z p (gh_baire_od Z real)) (Fin.cases (ob_of_od_l Z p no)
      (Fin.cases (ob_of_od_l Z p po) (Fin.cases (og ow) (Fin.cases (og iw)
      (Fin.cases hc (Fin.cases hb (fun j => j.elim0))))))))
  · intro v'
    have rd : φ.denote ρ v' ↔ M.mem v' R ∧ GhOperation Z w R N P o i c b v' := by
      simp only [φ,schema_eval,ghKWOperationOut_sat_l Z]
      rfl
    exact rd.trans ⟨fun h => gh_operation_unique Z real zero h.1 vr h.2 op,fun e => e.symm ▸ ⟨vr,op⟩⟩

theorem gh_kw_arithmetic_in_trace {Y a p w R N P o X T : M.Domain}
    (real : Baire_d J w R) (zero : ∀ v, ¬ M.mem v o)
    (ow : M.mem o w) (no : Od_d N) (po : Od_d P) (pair : KPair_d M p Y a)
    (trace : GhKWTrace Y R a X) (gen : GhGenerates Z w R N P o a T) : M.MemberSubset T X := by
  exact gen.2.2 X ((trace a).mpr ⟨gen.2.1.1 a gen.1,gh_kw_below_refl Z _ _⟩)
    (gh_kw_trace_closed Z real zero ow no po pair trace)

set_predicate GhKWZip / ghKWZip_m (w N o x y z) in M using Z,Z.1,J :=
  ⟪fn0_sat_l(w,w,z) ∧ ∀ i ∈ w,
    (GhEqual(i,o) → GhUnpack(w,N,z,i,x)) ∧ (¬ GhEqual(i,o) → GhUnpack(w,N,z,i,y))⟫

theorem gh_kw_zip_exists {w N R o x y : M.Domain} (real : Baire_d J w R)
    (np : Npair_d J w N) (xr : M.mem x R) (yr : M.mem y R) :
    ∃ z, GhKWZip Z w N o x y z := by
  obtainₛ (point) F,ff,h := ⟪i ∈ w ↦ r ∈ R |
    (GhEqual(i,o) ∧ GhEqual(r,x)) ∨ (¬ GhEqual(i,o) ∧ GhEqual(r,y))⟫ using J
  case value =>
    intro i _
    by_cases eq : i=o
    · exact ⟨x,xr,.inl ⟨eq,rfl⟩,fun _ t => ((t.resolve_right (fun v => v.1 eq)).2).symm⟩
    · exact ⟨y,yr,.inr ⟨eq,rfl⟩,fun _ t => ((t.resolve_left (fun v => eq v.1)).2).symm⟩
  obtain ⟨z,fn,un⟩ := real_sequence_flatten Z real np (fn0_of_function_l K ff)
  exact ⟨z,fn,fun i iw => ⟨fun eq => un i x ((h i x).mpr ⟨iw,.inl ⟨eq,rfl⟩⟩),
    fun ne => un i y ((h i y).mpr ⟨iw,.inr ⟨ne,rfl⟩⟩)⟩⟩

include Z in
theorem gh_kw_zip_unique {w N o x y z s : M.Domain} (np : Npair_d J w N)
    (hz : GhKWZip Z w N o x y z) (hs : GhKWZip Z w N o x y s) : z=s := by
  have one {a b : M.Domain} (ha : GhKWZip Z w N o x y a) (hb : GhKWZip Z w N o x y b)
      {k n} (kn : Rd_entry_d k n a) : Rd_entry_d k n b := by
    obtain ⟨kw,nw⟩ := ha.1.bound_l kn
    obtain ⟨i,j,iw,jw,ij⟩ := np_surj_l J np kw
    have step {v} (av : GhUnpack Z w N a i v) (bv : GhUnpack Z w N b i v) : Rd_entry_d k n b := by
      have jn := (av j jw n nw).mpr ⟨k,kw,ij,kn⟩
      obtain ⟨k',_,kk,vn⟩ := (bv j jw n nw).mp jn
      exact (np_unique_l J np kk ij) ▸ vn
    by_cases eq : i=o
    · exact step ((ha.2 i iw).1 eq) ((hb.2 i iw).1 eq)
    · exact step ((ha.2 i iw).2 eq) ((hb.2 i iw).2 eq)
  exact (fn0_function_l K hz.1).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K hs.1).1.1
    (fun _ _ => ⟨one hz hs,one hs hz⟩)

theorem gh_kw_join_below {w R Y a p N P o c : M.Domain} (real : Baire_d J w R)
    (np : Npair_d J w N) (no : Od_d N) (ow : M.mem o w) (zero : ∀ v, ¬ M.mem v o)
    (ar : M.mem a R) (cr : M.mem c R) (pair : KPair_d M p Y a) (low : GhKWBelow Y a c) :
    ∃ z, M.mem z R ∧ GhKWBelow Y a z ∧ ∀ T, GhGenerates Z w R N P o z T →
      M.mem a T ∧ M.mem c T := by
  obtain ⟨z,h⟩ := gh_kw_zip_exists (o:=o) Z real np ar cr
  let φ : UnarySchema 5 := ⟨closedₛ ghKWZip_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest⟩
  let ρ : Env M 5 := ⟨fun j => [w,N,o,a,c].get j,fun _ => w⟩
  have az : Ob_d p z := by
    apply ob_closed_l Z p φ ρ (Fin.cases (ob_ordinal_l Z p (real.1.isOrdinal K))
      (Fin.cases (ob_of_od_l Z p no) (Fin.cases (ob_ordinal_l Z p ((real.1.isOrdinal K).mem ow))
      (Fin.cases ((gh_kw_below_at Z pair).mp (gh_kw_below_refl Z _ _))
      (Fin.cases ((gh_kw_below_at Z pair).mp low) (fun j => j.elim0))))))
    intro z'
    have rd : φ.denote ρ z' ↔ GhKWZip Z w N o a c z' := by
      simp only [φ,schema_eval,ghKWZip_sat_l Z]
      rfl
    exact rd.trans ⟨fun h' => gh_kw_zip_unique Z np h' h,fun eq => eq.symm ▸ h⟩
  obtain ⟨s,os,sw⟩ := real.1.1.2 o ow
  obtain ⟨t,st,tw⟩ := real.1.1.2 s sw
  exact ⟨z,(real.2 z).mpr (fn0_function_l K h.1),(gh_kw_below_at Z pair).mpr az,
    fun _ g => ⟨g.2.1.2 s sw z g.1 z g.1 a ar (.inr ⟨o,ow,os,(h.2 o ow).1 rfl⟩),
    g.2.1.2 t tw z g.1 z g.1 c cr (.inr ⟨s,sw,st,(h.2 s sw).2
      (fun eq => zero o (eq ▸ os.predecessor_mem))⟩)⟩⟩

#print axioms gh_kw_arithmetic_in_trace
#print axioms gh_kw_join_below
end UltimateL.Intro.RankMarker
