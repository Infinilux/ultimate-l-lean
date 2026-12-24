import UBScaleSourcePool
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionTransfer

namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M N : Structure.{u}} (CM : M.Models ZFC) (W : N.Models ZF)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP W)
variable (e : CheckedMap M N)

include CM in
theorem prefix_cone {w Y F T s : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d I w Y F)
    (tree : Tree_d F T) (sF : M.mem s F) :
    ∃ S, Tree_d F S ∧ (∀ t, M.mem t S ↔ M.mem t T ∧ (M.MemberSubset t s ∨ M.MemberSubset s t)) ∧
      ∀ f, M.IsSetFunctionFromTo I f w Y →
        (Branch_d F S f ↔ Branch_d F T f ∧ M.MemberSubset s f) := by
  obtainₛ S,read := ⟪t ∈ T | t ⊆ s ∨ s ⊆ t⟫ using I
  obtain ⟨n,nw,sf⟩ := (fs s).mp sF
  have tr : Tree_d F S := by
    refine ⟨fun t h => tree.1 t ((read t).mp h).1,?_⟩
    intro t ts q qF qt
    obtain ⟨tt,sub⟩ := (read t).mp ts
    refine (read q).mpr ⟨tree.2 t tt q qF qt,?_⟩
    rcases sub with st | st
    · exact .inl (fun a aq => st a (qt a aq))
    · obtain ⟨m,mw,qf⟩ := (fs q).mp qF
      obtain ⟨_,_,tf⟩ := (fs t).mp (tree.1 t tt)
      exact ds_prefix_compare_l I Z.1 (hw.isOrdinal (ZF.modelsKP Z)) mw nw qf sf tf.1 qt st
  refine ⟨S,tr,read,fun f ff => ⟨?_,?_⟩⟩
  · intro br
    have bt : Branch_d F T f := fun p pf psub => ((read p).mp (br p pf psub)).1
    obtain ⟨m,success,mw⟩ := hw.1.2 n nw
    obtain ⟨p,pf,cut,_⟩ := ds_prefix_l I Z hw ff mw
    have pfF := (fs p).mpr ⟨m,mw,pf⟩
    have psub := (ds_restrict_iff_l I pf ff.1).mp cut
    rcases ((read p).mp (br p pfF psub)).2 with ps | sp
    · obtain ⟨v,_,nv⟩ := pf.2.2 n success.predecessor_mem
      have ns := sf.input_mem_of_pairMember (nv.elim fun q h => ⟨q,h.1,ps q h.2⟩)
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) n ns).elim
    · exact ⟨bt,fun a as => psub a (sp a as)⟩
  · rintro ⟨bt,sub⟩ p pf psub
    obtain ⟨m,mw,pfn⟩ := (fs p).mp pf
    exact (read p).mpr ⟨bt p pf psub,
      ds_prefix_compare_l I Z.1 (hw.isOrdinal (ZF.modelsKP Z)) mw nw pfn sf ff.1 psub sub⟩

include CM W in
theorem old_prefix_real_branch {w Y Λ F T x s : M.Domain}
    (hw : M.IsOmega w) (hw' : N.IsOmega (e.map w))
    (prod : M.IsCartesianProduct I Y w Λ)
    (fs : Fseq_space_d I w Y F) (tree : Tree_d F T)
    (fx : M.IsSetFunctionFromTo I x w w) (sF : M.mem s F)
    {p : N.Domain}
    (pf : N.IsSetFunctionFromTo J p (e.map w) (e.map Y))
    (pb : Branch_d (e.map F) (e.map T) p)
    (px : N.IsLeftFunctionProjection J (e.map x) p (e.map w) (e.map w))
    (sp : N.MemberSubset (e.map s) p) :
    ∃ q, M.IsSetFunctionFromTo I q w Y ∧ Branch_d F T q ∧
      M.IsLeftFunctionProjection I x q w w ∧ M.MemberSubset s q := by
  obtain ⟨S,treeS,read,branch⟩ := prefix_cone CM hw fs tree sF
  have fsN := image_fseq_l Z W e.map e.inj e.full hw hw' fs
  have prs : Branch_d (e.map F) (e.map S) p := by
    intro t tf tp
    obtain ⟨a,aF,rfl⟩ := (e.full F t).mp tf
    have aT := e.mem.mp (pb _ (e.mem.mpr aF) tp)
    obtain ⟨n,nw,an⟩ := fsN (e.map a) |>.mp (e.mem.mpr aF)
    obtain ⟨m,mw,sm⟩ := fsN (e.map s) |>.mp (e.mem.mpr sF)
    have comp := ds_prefix_compare_l J W.1 (hw'.isOrdinal (ZF.modelsKP W)) nw mw an sm pf.1 tp sp
    exact e.mem.mpr ((read a).mpr ⟨aT,comp.elim
      (fun h => .inl ((image_subset_iff_l e.map e.inj e.full).mp h))
      (fun h => .inr ((image_subset_iff_l e.map e.inj e.full).mp h))⟩)
  obtain ⟨q,qf,qb,qx⟩ := tp_projection_reflect_l Z W e.map e.inj e.full hw hw'
    (ZFC.dc_l I CM hw) prod fs treeS fx ⟨p,pf,prs,px⟩
  exact ⟨q,qf,((branch q qf).mp qb).1,qx,((branch q qf).mp qb).2⟩

/-- Literal leftmost branch, minimizing right labels among all full
branches with the same real and the same preceding full letters. -/
def LeastBranch (ZF0 : M.Models ZF) (w Y F T x b : M.Domain) : Prop :=
  (M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZF0)) b w Y ∧ Branch_d F T b ∧ M.IsLeftFunctionProjection (kp_pair_l (ZF.modelsKP ZF0)) x b w w) ∧
    ∀ n, M.mem n w → ∀ a u α, Rd_entry_d n u b → KPair_d M u a α →
    ∀ p, (M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZF0)) p w Y ∧ Branch_d F T p ∧ M.IsLeftFunctionProjection (kp_pair_l (ZF.modelsKP ZF0)) x p w w) →
    (∀ k, M.mem k n → ∀ y, Rd_entry_d k y b → Rd_entry_d k y p) →
    ∀ v β, Rd_entry_d n v p → KPair_d M v a β → ¬ M.mem β α

include CM W in
theorem least_branch_checked_absolute {w Y Λ F T x b : M.Domain}
    (hw : M.IsOmega w) (hw' : N.IsOmega (e.map w))
    (prod : M.IsCartesianProduct I Y w Λ)
    (fs : Fseq_space_d I w Y F) (tree : Tree_d F T)
    (left : LeastBranch Z w Y F T x b) :
    LeastBranch W (e.map w) (e.map Y) (e.map F) (e.map T) (e.map x) (e.map b) := by
  have fsN := image_fseq_l Z W e.map e.inj e.full hw hw' fs
  have prodN := image_product_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W))
    e.map e.inj e.full prod
  obtain ⟨d,dl⟩ := tp_left_l I Z prod
  have dN := dl.image_l Z W e.map e.inj e.full
  have bf := checked_function Z W e left.1.1
  have xp := (dN.projection_l J W bf).mp
    (image_fseq_recode_l Z W e.map e.inj e.full dl.1 left.1.1
      ((dl.projection_l I Z left.1.1).mpr left.1.2.2))
  have bbr : Branch_d (e.map F) (e.map T) (e.map b) := by
    intro p pf sub
    obtain ⟨q,qf,rfl⟩ := (e.full F p).mp pf
    exact e.mem.mpr (left.1.2.1 q qf ((image_subset_iff_l e.map e.inj e.full).mp sub))
  refine ⟨⟨bf,bbr,xp⟩,?_⟩
  intro n nw a u α nu ua p ⟨pf,pb,px⟩ same v β nv va ba
  obtain ⟨n,nw₀,rfl⟩ := (e.full w n).mp nw
  obtain ⟨u,uy,rfl⟩ := (e.full Y u).mp (bf.output_mem_of_pairMember nu)
  obtain ⟨a,aw,α,αΛ,ua₀⟩ := (prod u).mp uy
  have ua' := image_kpair_l e.map e.full ua₀
  obtain ⟨rfl,rfl⟩ := kpair_injective_l N ua ua'
  obtain ⟨v,vy,rfl⟩ := (e.full Y v).mp (pf.output_mem_of_pairMember nv)
  obtain ⟨a',a'w,β,βΛ,va₀⟩ := (prod v).mp vy
  obtain ⟨ae,rfl⟩ := kpair_injective_l N va (image_kpair_l e.map e.full va₀)
  obtain rfl := e.inj ae
  obtain ⟨m,sm,mw⟩ := hw.1.2 n nw₀
  obtain ⟨s,sf,cut,_⟩ := ds_prefix_l J W hw' pf (e.mem.mpr mw)
  have ss := (ds_restrict_iff_l J sf pf.1).mp cut
  have sF := (fsN s).mpr ⟨e.map m,e.mem.mpr mw,sf⟩
  obtain ⟨s,sF₀,rfl⟩ := (e.full F s).mp sF
  obtain ⟨q,qf,qb,qx,sq⟩ := old_prefix_real_branch CM W e hw hw' prod fs tree left.1.2.2.1
    sF₀ pf pb px ss
  have sqN := (image_subset_iff_l e.map e.inj e.full).mpr sq
  have qv {i y : M.Domain} (im : M.mem i m) (iy : Rd_entry_d (e.map i) (e.map y) p) :
      Rd_entry_d i y q := by
    have row := (cut.2 (e.map i) (e.map y)).mpr ⟨e.mem.mpr im,iy⟩
    exact (checked_rd_iff Z W e i y q).mpr
      (row.elim fun d hd => ⟨d,hd.1,sqN d hd.2⟩)
  exact left.2 n nw₀ a u α ((checked_rd_iff Z W e n u b).mpr nu) ua₀ q ⟨qf,qb,qx⟩
    (fun k kn y ky => qv ((sm k).mpr (.inl kn))
      (same (e.map k) (e.mem.mpr kn) (e.map y) ((checked_rd_iff Z W e k y b).mp ky)))
    v β (qv sm.predecessor_mem nv) va₀ (e.mem.mp ba)

#print axioms prefix_cone
#print axioms old_prefix_real_branch
#print axioms least_branch_checked_absolute
end UltimateL.HODSeat.UBScaleSource

