import UltimateL_WoodinGHReadyNativeEval
import YesMetaZFC.Model.SetTheory.Internal.OrdinalFoldSource
import YesMetaZFC.Model.SetTheory.Internal.SyntaxSource

/-! Local evaluation tables on a fixed assignment space are absolute
for transitive rud-closed sources; no rank segment or KP assumption. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {T : M.Domain} (tr : M.TransitiveSet T)
  (nt : Nonempty {x // M.mem x T}) (rud : Rd_closed_d T)
local_alias "N" => rt_model_l T nt
local_alias "P" => gh_rud_pair Z rud
local_alias "I" => rt_pair_l tr nt Z.1 P

/-- The actual assignment space relative to the carrier U. -/
def GhRelativeAssignments (U w X E : M.Domain) : Prop :=
  M.mem E U ∧ ∀ h, M.mem h U → (M.mem h E ↔ M.IsSetFunctionFromTo J h w X)

theorem gh_assignments_read (w X E : (N).Domain) :
    (N).IsFunctionSpace I E w X ↔ GhRelativeAssignments Z T w.val X.val E.val := by
  have fn := rt_function_from_l tr nt Z.1 (KP.exists_pair K) P
  exact ⟨fun h => ⟨E.property,fun _ ht => (h ⟨_,ht⟩).trans (fn ⟨_,ht⟩ w X)⟩,
    fun h x => (h.2 x.val x.property).trans (fn x w X).symm⟩

theorem gh_assignments_restrict {U w X E : M.Domain}
    (tu : M.MemberSubset T U) (et : M.mem E T) (h : GhRelativeAssignments Z U w X E) :
    GhRelativeAssignments Z T w X E := ⟨et,fun x xt => h.2 x (tu x xt)⟩

theorem gh_assignments_unique {w X D E : M.Domain}
    (d : GhRelativeAssignments Z T w X D) (e : GhRelativeAssignments Z T w X E)
    (trans : M.TransitiveSet T) : D = E :=
  Z.1.eq_of_same_members D E (fun y => by
    by_cases h : M.mem y T
    · exact (d.2 y h).trans (e.2 y h).symm
    exact iff_of_false (fun hd => h (trans D d.1 y hd)) (fun he => h (trans E e.1 y he)))

/-- A local positive instance, with its fixed assignment set E.  Only
finitely many objects need to be kept. H encodes *all* internal rows,
including those that are nonstandard from the outside. -/
def GhFixedLocal (U w X e a s x E : M.Domain) : Prop :=
  ∃ c R n f g m F k H Y,
    M.mem c U ∧ M.mem R U ∧ M.mem n U ∧ M.mem f U ∧ M.mem g U ∧
    M.mem m U ∧ M.mem F U ∧ M.mem k U ∧ M.mem H U ∧ M.mem Y U ∧
    Smem_d J c X R ∧ M.mem x X ∧ M.mem n w ∧ M.IsSetFunctionFromTo J s n X ∧
    Senv_fill_d J w e n s f ∧ Senv_update_d J f e x g ∧ Sformula_d J w a m F k ∧
    Seval_d J X R E F m H ∧ Rd_entry_d k Y H ∧ M.mem g Y

set_option maxHeartbeats 2000000 in
theorem gh_fixed_local_read (w X e a s x : (N).Domain) :
    Ssk_mem_d I w X e a e s x ↔
      ∃ E, GhRelativeAssignments Z T w.val X.val E ∧
        GhFixedLocal Z T w.val X.val e.val a.val s.val x.val E := by
  have mf := rt_smem_l Z.1 (KP.exists_pair K) tr nt P
  have fn := rt_function_from_l tr nt Z.1 (KP.exists_pair K) P
  have fill := gh_rud_fill Z tr nt rud
  have up := gh_rud_update Z tr nt rud
  have syn := rt_sformula_l K tr nt P
  have eval := gh_rud_seval Z tr nt rud
  have en := rt_entry_l tr nt Z.1
  constructor
  · rintro ⟨c,R,sm,xx,n,f,g,nw,sf,hf,hg,X',R',E,m,F,k,mdl,form,space,H,Y,tab,ky,gy⟩
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I sm.1 mdl
    exact ⟨E.val,(gh_assignments_read Z tr nt rud w X E).mp space,
      c.val,R.val,n.val,f.val,g.val,m.val,F.val,k.val,H.val,Y.val,
      c.property,R.property,n.property,f.property,g.property,m.property,F.property,k.property,H.property,Y.property,
      (mf c X R).mp sm,xx,nw,(fn s n X).mp sf,(fill w e n s f).mp hf,
      (up f e x g).mp hg,(syn w a m F k).mp form,(eval X R E F m H).mp tab,(en k Y H).mp ky,gy⟩
  rintro ⟨E,space,c,R,n,f,g,m,F,k,H,Y,ct,rt,nt',ft,gt,mt,Ft,kt,Ht,Yt,sm,xx,nw,sf,hf,hg,form,tab,ky,gy⟩
  let E' : (N).Domain := ⟨E,space.1⟩
  let c' : (N).Domain := ⟨c,ct⟩
  let R' : (N).Domain := ⟨R,rt⟩
  let n' : (N).Domain := ⟨n,nt'⟩
  let f' : (N).Domain := ⟨f,ft⟩
  let g' : (N).Domain := ⟨g,gt⟩
  let m' : (N).Domain := ⟨m,mt⟩
  let F' : (N).Domain := ⟨F,Ft⟩
  let k' : (N).Domain := ⟨k,kt⟩
  let H' : (N).Domain := ⟨H,Ht⟩
  let Y' : (N).Domain := ⟨Y,Yt⟩
  have sm' := (mf c' X R').mpr sm
  exact ⟨c',R',sm',xx,n',f',g',nw,(fn s n' X).mpr sf,(fill w e n' s f').mpr hf,
    (up f' e x g').mpr hg,X,R',E',m',F',k',sm'.1,(syn w a m' F' k').mpr form,
    (gh_assignments_read Z tr nt rud w X E').mpr space,
    H',Y',(eval X R' E' F' m' H').mpr tab,(en k' Y' H').mpr ky,gy⟩

theorem gh_fixed_local_mono {U w X e a s x E : M.Domain} (tu : M.MemberSubset T U)
    (h : GhFixedLocal Z T w X e a s x E) : GhFixedLocal Z U w X e a s x E := by
  obtain ⟨c,R,n,f,g,m,F,k,H,Y,ct,rt,nt',ft,gt,mt,Ft,kt,Ht,Yt,rest⟩ := h
  exact ⟨c,R,n,f,g,m,F,k,H,Y,tu c ct,tu R rt,tu n nt',tu f ft,tu g gt,tu m mt,tu F Ft,
    tu k kt,tu H Ht,tu Y Yt,rest⟩

/-- Once the actual assignment space E is retained, the exclusion clause
inside Od_local can be checked against the positive rows for this same E. -/
theorem gh_od_local_read (w X e a s x : (N).Domain) :
    Od_local_d I w X e a s x ↔
      ∃ E, GhRelativeAssignments Z T w.val X.val E ∧
        GhFixedLocal Z T w.val X.val e.val a.val s.val x.val E ∧
        ∀ y, M.mem y T → GhFixedLocal Z T w.val X.val e.val a.val s.val y E → y = x.val := by
  have eq := gh_fixed_local_read Z tr nt rud w X e a s
  constructor
  · rintro ⟨pos,uniq⟩
    obtain ⟨E,es,ep⟩ := (eq x).mp pos
    exact ⟨E,es,ep,fun y yt hy => congrArg Subtype.val (uniq ⟨y,yt⟩
      ((eq ⟨y,yt⟩).mpr ⟨E,es,hy⟩))⟩
  rintro ⟨E,es,ep,uniq⟩
  refine ⟨(eq x).mpr ⟨E,es,ep⟩,fun y hy => ?_⟩
  obtain ⟨D,ds,dp⟩ := (eq y).mp hy
  have same := gh_assignments_unique Z ds es tr
  subst D
  exact Subtype.ext (uniq y.val y.property dp)

#print axioms gh_fixed_local_read
#print axioms gh_od_local_read
end UltimateL.Intro.RankMarker
