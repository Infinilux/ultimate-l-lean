import UltimateL_WoodinGHNormPairMatrix
import UltimateL_WoodinGHReadyFoldTape

/-! A bounded check of the actual ordinal parameter sequence, including
internally nonstandard lengths. Restrictions are read on the original
graph; they are not assumed themselves to belong to the small carrier. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1700000

set_predicate GhNormFoldRead / ghNormFoldRead_m (n F H b a) in M using K :=
  ⟪∃ j ∈ n, KP.succ0_sat_l(n,j) ∧ rd_entry0_sat_l(j,b,H) ∧ rd_entry0_sat_l(j,a,F) ∧
       KP.ord0_sat_l(b) ∧ KP.ord0_sat_l(a)⟫
theorem gh_norm_fold_read_delta {k} (n F H b a : Term k) : (ghNormFoldRead_m n F H b a).IsDelta0 :=
  .existsMem _ <| .conj (KP.succ0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <|
  .conj (KP.ord0_delta_l _) (KP.ord0_delta_l _)

theorem gh_norm_fold_read {n F H L b a : M.Domain} (on : M.IsOrdinal n) (dom : M.IsDomainOf J n L)
    (agree : ∀j,M.mem j n → ∀z,Rd_entry_d j z H ↔ Rd_entry_d j z L) :
    GhNormFoldRead (M:=M) n F H b a ↔ Oc_read_d J F L b a := by
  constructor
  · rintro ⟨j,jn,next,jb,ja,ob,oa⟩
    exact ⟨n,j,dom,next,on.mem jn,(agree j jn b).mp jb,ja,ob,oa⟩
  · rintro ⟨m,j,d,next,_,jb,ja,ob,oa⟩
    have eq := d.eq Z.1 dom
    subst m
    exact ⟨j,next.predecessor_mem,next,(agree j next.predecessor_mem b).mpr jb,ja,ob,oa⟩

set_predicate GhNormFoldStep / ghNormFoldStep_m (T n F H c) in M using K :=
 ⟪(∃ b ∈ T,∃ a ∈ T,GhNormFoldRead(n,F,H,b,a) ∧ GhNormPairMatrix(T,b,a,c)) ∨
   (¬∃ b ∈ T,∃ a ∈ T,GhNormFoldRead(n,F,H,b,a)) ∧ (∀ x ∈ c,⊥)⟫
theorem gh_norm_fold_step_delta {k} (T n F H c : Term k) : (ghNormFoldStep_m T n F H c).IsDelta0 :=
 .disj (.existsMem _ (.existsMem _ (.conj (gh_norm_fold_read_delta ..) (gh_norm_pair_matrix_delta ..))))
  (.conj (.neg (.existsMem _ (.existsMem _ (gh_norm_fold_read_delta ..)))) (.forallMem _ .falsum))

theorem gh_norm_fold_step {T n F H L c : M.Domain} (tr : M.TransitiveSet T) (ft : M.mem F T) (ht : M.mem H T)
    (on : M.IsOrdinal n) (dom : M.IsDomainOf J n L)
    (agree : ∀j,M.mem j n → ∀z,Rd_entry_d j z H ↔ Rd_entry_d j z L) :
    GhNormFoldStep (M:=M) T n F H c ↔ GhStepTape Z T F L c := by
  have read := fun b a => gh_norm_fold_read Z (F:=F) (b:=b) (a:=a) on dom agree
  constructor
  · rintro (⟨b,_,a,_,r,p⟩|⟨no,empty⟩)
    · exact .inl ⟨b,a,(read b a).mp r,(gh_norm_pair_matrix_read Z).mp p⟩
    · refine .inr ⟨?_,empty⟩
      rintro ⟨b,a,r⟩
      have h := (read b a).mpr r
      obtain ⟨j,_,_,jb,ja,_,_⟩ := h
      exact no ⟨b,(rd_entry_transitive_l tr ht jb).2,a,(rd_entry_transitive_l tr ft ja).2,(read b a).mpr r⟩
  · rintro (⟨b,a,r,p⟩|⟨no,empty⟩)
    · exact .inl ⟨b,p.1,a,p.2.1,(read b a).mpr r,(gh_norm_pair_matrix_read Z).mpr p⟩
    · exact .inr ⟨fun ⟨b,_,a,_,h⟩=>no ⟨b,a,(read b a).mp h⟩,empty⟩

set_predicate GhNormSeqMatrix / ghNormSeqMatrix_m (T w F c) in M using K :=
 ⟪∃ n ∈ w,∃ b ∈ T,∃ H ∈ T,Fn0_d(n,T,F) ∧
   (∀i∈n,∀y∈T,rd_entry0_sat_l(i,y,F) → KP.ord0_sat_l(y)) ∧ Fn0_d(n,T,H) ∧
   (∀i∈n,∀y∈T,rd_entry0_sat_l(i,y,H) → GhNormFoldStep(T,i,F,H,y)) ∧
   GhNormFoldStep(T,n,F,H,b) ∧ GhNormPairMatrix(T,n,b,c)⟫
theorem gh_norm_seq_matrix_delta {k} (T w F c : Term k) : (ghNormSeqMatrix_m T w F c).IsDelta0 :=
 .existsMem _ <| .existsMem _ <| .existsMem _ <| .conj (fn0_delta_l ..) <|
 .conj (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (KP.ord0_delta_l _)))) <|
 .conj (fn0_delta_l ..) <| .conj (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (gh_norm_fold_step_delta ..)))) <|
 .conj (gh_norm_fold_step_delta ..) (gh_norm_pair_matrix_delta ..)

theorem gh_norm_seq_matrix_read {T w F c : M.Domain} (hw : M.IsOmega w) (tr : M.TransitiveSet T) (ft : M.mem F T) :
    GhNormSeqMatrix (M:=M) T w F c ↔ GhSeqTape Z T w F c := by
  have into {n g : M.Domain} (seq : M.IsSequenceOfLength J g n) (gt : M.mem g T) : Fn0_d n T g :=
    fn0_of_function_l K ⟨seq.2.1,seq.2.2,fun j jn=>by
      obtain ⟨y,jy⟩ := (seq.2.2 j).mp jn
      exact ⟨y,(rd_entry_transitive_l tr gt jy).2,jy⟩⟩
  constructor
  · rintro ⟨n,nw,b,_,H,ht,fg,ord,hg,rows,last,pair⟩
    have on := (hw.isOrdinal K).mem nw
    have fh := fn0_function_l K hg
    have ff := fn0_function_l K fg
    refine ⟨n,b,H,ht,nw,⟨⟨on,ff.1,ff.2.1⟩,fun i hi y iy=>ord i hi y (fg.bound_l iy).2 iy⟩,
      ⟨on,fh.1,fh.2.1⟩,?_,(gh_norm_fold_step Z tr ft ht on fh.2.1 (fun _ _ _=>Iff.rfl)).mp last,
      (gh_norm_pair_matrix_read Z).mp pair⟩
    intro i hi y iy
    obtainₛ L,res := ⟪H ↾ i⟫ using J
    have dom := res.isDomainOf fh.2.1 (on.transitive i hi)
    exact ⟨L,res,(gh_norm_fold_step Z tr ft ht (on.mem hi) dom
       (fun j jn y=>(res.2 j y).trans (and_iff_right jn) |>.symm)).mp (rows i hi y (hg.bound_l iy).2 iy)⟩
  · rintro ⟨n,b,H,ht,nw,fo,ho,rows,last,pair⟩
    have on := (hw.isOrdinal K).mem nw
    have fg := into fo.1 ft
    have hg := into ho ht
    refine ⟨n,nw,b,pair.2.1,H,ht,fg,fun i hi y _ iy=>fo.2 i hi y iy,hg,?_,
      (gh_norm_fold_step Z tr ft ht on ho.2.2 (fun _ _ _=>Iff.rfl)).mpr last,
      (gh_norm_pair_matrix_read Z).mpr pair⟩
    intro i hi y _ iy
    obtain ⟨L,res,h⟩ := rows i hi y iy
    have dom := res.isDomainOf ho.2.2 (on.transitive i hi)
    exact (gh_norm_fold_step Z tr ft ht (on.mem hi) dom
       (fun j jn y=>(res.2 j y).trans (and_iff_right jn) |>.symm)).mpr h

#print axioms gh_norm_seq_matrix_read
#print axioms gh_norm_seq_matrix_delta
end UltimateL.Intro.RankMarker
