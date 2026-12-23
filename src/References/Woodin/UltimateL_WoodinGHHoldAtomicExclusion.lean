import UltimateL_WoodinGHHoldPivotCompetition

/-! An actual new existential witness cannot first win at a positive atomic
instruction. This uses the cut ranks and rudimentary singleton closure,
not a fixed-assignment return or any global elementarity assumption. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w C Y V E U D x y q α r u v b : M.Domain}

noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

include Z in
private theorem old_singleton {z : M.Domain} (tc : M.TransitiveSet C)
    (rc : Rd_closed_d C) (ty : M.TransitiveSet Y) (cy : M.MemberSubset C Y)
    (vc : M.mem V C) (uy : M.mem U Y) (left : Vr_d C α V) (right : Vr_d Y α U)
    (zv : M.mem z V) (vu : M.mem v U) (inside : M.mem z v) :
    ∃ t, M.mem t V ∧ M.mem z t := by
  obtain ⟨t,ct,pair⟩ := gh_rud_pair Z rc z z (tc V vc z zv) (tc V vc z zv)
  have sub : M.MemberSubset t v := fun a at' =>
    ((pair a).mp at').elim (fun eq => eq ▸ inside) (fun eq => eq ▸ inside)
  have keep := right
  obtain ⟨S,F,_,_,read⟩ := right
  obtain ⟨i,ia,A,as',fA,va⟩ := (read v (ty U uy v vu)).2.2.2.mp vu
  have tu := (read t (cy t ct)).2.2.2.mpr ⟨i,ia,A,as',fA,fun z zt => va z (sub z zt)⟩
  exact ⟨t,gh_rich_rank_up Z ty tc uy vc keep left tu ct,
    (pair z).mpr (.inl rfl)⟩

private theorem replace_value {i t a : M.Domain} (nv : ¬ M.mem v V)
    (old : M.IsSetFunctionFromTo J u w V) (up : Senv_update_d J u i v b)
    (put : Senv_update_d J u i t a) (k z : M.Domain) (kz : M.PairMember J k z b) :
    M.PairMember J k (if z = v then t else z) a := by
  classical
  rcases (up.2 k z).mp kz with ⟨rfl,rfl⟩|⟨ki,zu⟩
  · simp only [ite_true]
    exact (put.2 _ _).mpr (.inl ⟨rfl,rfl⟩)
  have ne : z ≠ v := fun eq => nv (eq ▸ old.output_mem_of_pairMember zu)
  rw [ite_eq_right ne]
  exact (put.2 _ _).mpr (.inr ⟨ki,zu⟩)

set_option maxHeartbeats 5400000 in
theorem gh_hold_atomic_excluded (hw : M.IsOmega w)
    (tc : M.TransitiveSet C) (rc : Rd_closed_d C) (ty : M.TransitiveSet Y)
    (cy : M.MemberSubset C Y)
    (first : GhCutFrame Z C w q x α V E) (second : GhCutFrame Z Y w q y α U D)
    (hit : GhHoldAt Z w q x α V U E D r u v b) :
    ∃ m F k g d i j a R G, GhExitTape Z w q x α V m F k g ∧ M.mem r m ∧
      Rd_entry_d r d F ∧ Sop_d J 3 d i j ∧ M.mem j r ∧
      Smem_d J a U R ∧ Seval_d J U R D F m G ∧ Senv_update_d J u i v b ∧
      Ssat_d J U R D F m j b ∧ (∀ z, M.mem z V → ∀ h, Senv_update_d J u i z h →
        ¬ Ssat_d J U R D F m j h) ∧
      ∀ t a l, Rd_entry_d j t F → ¬(Sop_d J 0 t a l ∨ Sop_d J 1 t a l) := by
  classical
  obtain ⟨m,F,k,g,c,a,S,R,H,G,tape,sm,sn,ev,ev',_,_,rm,ue,_,d,i,j,
    rd,op,iw,jr,vu,nv,up,pos,absent⟩ := hit
  obtain ⟨c',S',H',src⟩ := gh_hold_table Z hw tc rc first tape
  obtain ⟨_,_,_,pr,_,_⟩ := gh_hold_contents Z src
  obtain ⟨uv,de,stable,_⟩ := gh_hold_nested Z tc rc ty cy first second
  obtain ⟨_,_,inC,levC,_⟩ := gh_hold_domain Z first
  obtain ⟨_,_,inY,levY,_⟩ := gh_hold_domain Z second
  have old := (stable u ue).1
  obtain ⟨e,evV,_⟩ := old.2.2 i iw
  have jm := pr.2.1.1.transitive r rm j jr
  have bd := gh_hold_sat_mem Z pr ev' jm pos
  refine ⟨m,F,k,g,d,i,j,a,R,G,tape,rm,rd,op,jr,sn,ev',up,pos,absent,?_⟩
  intro t a l jt atom
  rcases atom with rel|eq
  · rw [ssat_op_l J Z pr ev' jt 0 rel b,and_iff_right bd] at pos
    obtain ⟨z,s,az,ls,zs⟩ := pos
    have zmem := ((sn.2 z s).mp zs).2.2
    have ne : z ≠ v := by
      intro eqz
      subst z
      rcases (up.2 l s).mp ls with ⟨_,rfl⟩|⟨_,oldS⟩
      · exact KP.mem_irrefl_d K _ zmem
      exact (gh_hold_nested Z tc rc ty cy first second).2.2.2 v vu nv
        (tc s (tc V inC s (old.output_mem_of_pairMember oldS)) v zmem)
    have existsOld : ∃ z₀, M.mem z₀ V ∧ M.mem z (if s = v then z₀ else s) := by
      by_cases eqs : s = v
      · subst s
        have zv := ((up.2 a z).mp az).elim (fun h => (ne h.2).elim)
          (fun h => old.output_mem_of_pairMember h.2)
        obtain ⟨z₀,z₀v,zz₀⟩ := old_singleton Z tc rc ty cy inC inY levC levY zv vu zmem
        exact ⟨z₀,z₀v,by simpa only [ite_true] using zz₀⟩
      exact ⟨e,evV,by simpa only [ite_eq_right eqs] using zmem⟩
    obtain ⟨z₀,z₀v,member⟩ := existsOld
    obtain ⟨b₀,upd,bfn⟩ := senv_update_exists_l J Z old iw z₀v
    have bE := (stable u ue).2 i iw z₀ z₀v b₀ upd
    apply absent z₀ z₀v b₀ upd
    rw [ssat_op_l J Z pr ev' jt 0 rel b₀,and_iff_right (de b₀ bE)]
    have az₀ := replace_value Z nv old up upd a z az
    rw [ite_eq_right ne] at az₀
    have ls₀ := replace_value Z nv old up upd l s ls
    exact ⟨z,_,az₀,ls₀,(sn.2 _ _).mpr ⟨uv _ (bfn.output_mem_of_pairMember az₀),
      uv _ (bfn.output_mem_of_pairMember ls₀),member⟩⟩
  rw [ssat_op_l J Z pr ev' jt 1 eq b,and_iff_right bd] at pos
  obtain ⟨z,az,lz⟩ := pos
  obtain ⟨b₀,upd,_⟩ := senv_update_exists_l J Z old iw evV
  have bE := (stable u ue).2 i iw e evV b₀ upd
  apply absent e evV b₀ upd
  rw [ssat_op_l J Z pr ev' jt 1 eq b₀,and_iff_right (de b₀ bE)]
  exact ⟨_,replace_value Z nv old up upd a z az,replace_value Z nv old up upd l z lz⟩

#print axioms gh_hold_atomic_excluded
end UltimateL.Intro.RankMarker
