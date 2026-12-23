import UltimateL_WoodinGHScottModel

/-! Internal well-foundedness of membership on each set-sized
family of representatives. The descending sequence is indexed by
the model's own ω and all tests are intersected in that model. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhEdgeAt / ghEdgeAt_m (f g i) in M :=
  ⟪∃ x y, rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(i,y,g) ∧ x ∈ y⟫

set_predicate GhNuMem / ghNuMem_m (U f g) in M :=
  ⟪∃ D ∈ U, ∀ i ∈ D, GhEdgeAt(f,g,i)⟫

set_predicate GhNuEq / ghNuEq_m (U f g) in M :=
  ⟪∃ D ∈ U, ∀ i ∈ D, ∃ x, rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(i,x,g)⟫

set_predicate GhNuOrder / ghNuOrder_m (A U L) in M :=
  ⟪∀ f g, rd_entry0_sat_l(f,g,L) ↔ f ∈ A ∧ g ∈ A ∧ GhNuMem(U,f,g)⟫

variable {ω κ X A U L : M.Domain} (hw : M.IsOmega ω) (wk : M.mem ω κ) (dc : Dc_d J ω)
    (ultra : Maximal_d (ℳ := M) κ U) (cc : Ed_complete_d κ κ U)

theorem gh_nu_eq_iff {f g : Nu_rep_m J κ} :
    GhNuEq (M := M) U f.graph g.graph ↔ Nu_eq_d J U f g := by
  constructor
  · rintro ⟨D,du,h⟩
    refine ⟨D,du,fun i hi => ?_⟩
    obtain ⟨x,a,b⟩ := h i hi
    exact ⟨x,x,a,b,rfl⟩
  · rintro ⟨D,du,h⟩
    refine ⟨D,du,fun i hi => ?_⟩
    obtain ⟨x,_,a,b,rfl⟩ := h i hi
    exact ⟨x,a,b⟩

set_option maxHeartbeats 1400000 in
include hw wk dc ultra cc in
theorem gh_nu_wf (words : Rq_words_d κ X A) (law : GhNuOrder (M := M) A U L) :
    Wf_rel_d A L := by
  intro B ba ne
  apply Classical.byContradiction
  intro no
  obtainₛ T,_tr,t := ⟪f,g ∈ B | rd_entry0_sat_l(g,f,L)⟫ using J
  obtain ⟨a,ab⟩ := ne
  have serial f (fb : M.mem f B) : ∃ g, M.mem g B ∧ Rd_entry_d f g T := by
    apply Classical.byContradiction
    intro bad
    exact no ⟨f,fb,fun g gb gf => bad ⟨g,gb,(t f g).mpr ⟨fb,gb,gf⟩⟩⟩
  obtain ⟨F,fn,_,step⟩ := dc B T a ab serial
  obtainₛ (point) G,gf,read := ⟪n ∈ ω ↦ D ∈ U |
    ∃ m ∈ ω, ∃ f g, Formula.satisfies_isSuccessor_iff(m,n) ∧ rd_entry0_sat_l(n,f,F) ∧
      rd_entry0_sat_l(m,g,F) ∧ ∀ i, i ∈ D ↔ i ∈ κ ∧ GhEdgeAt(g,f,i)⟫ using J
  case value =>
    intro n nw
    obtain ⟨m,s,mw⟩ := hw.1.2 n nw
    obtain ⟨f,_,nf⟩ := fn.2.2 n nw
    obtain ⟨g,_,mg⟩ := fn.2.2 m mw
    obtain ⟨C,cu,c⟩ := ((law g f).mp (((t f g).mp (step n m f g s nf mg)).2.2)).2.2
    obtainₛ D,d := ⟪i ∈ κ | GhEdgeAt(g,f,i)⟫
    have du := ultra.1.2.2.1 C D cu (fun i ic => (d i).mpr ⟨ultra.1.1 C cu i ic,c i ic⟩)
      (fun i id => ((d i).mp id).1)
    refine ⟨D,du,⟨m,mw,f,g,s,nf,mg,d⟩,?_⟩
    rintro V ⟨_,_,_,_,s',nf',mg',v⟩
    obtain rfl := s.eq Z.1 s'
    obtain rfl := fn.1.2 _ _ _ nf nf'
    obtain rfl := fn.1.2 _ _ _ mg mg'
    exact Z.1.eq_of_same_members _ _ fun i => (d i).trans (v i).symm
  obtain ⟨C,cu,all⟩ := cc ω wk G (fn0_of_function_l K gf)
  obtain ⟨i,ic⟩ := ultra.2.1 C cu
  have ik := ultra.1.1 C cu i ic
  obtainₛ Y,y := ⟪x ∈ X | ∃ n ∈ ω, ∃ f, rd_entry0_sat_l(n,f,F) ∧ rd_entry0_sat_l(i,x,f)⟫
  have nonempty : ∃ x, M.mem x Y := by
    obtain ⟨n,_,nw⟩ := hw.1.1
    obtain ⟨f,fb,nf⟩ := fn.2.2 n nw
    obtain ⟨x,xx,ix⟩ := ((words f).mp (ba f fb)).2.1 i ik
    exact ⟨x,(y x).mpr ⟨xx,n,nw,f,nf,ix⟩⟩
  obtain ⟨x,xy,low⟩ := KP.mem_minimal_exists_d K nonempty
  obtain ⟨_,n,nw,f,nf,ix⟩ := (y x).mp xy
  obtain ⟨D,du,nd⟩ := gf.2.2 n nw
  obtain ⟨_,m,mw,_,g,_,nf',mg,d⟩ := (read n D).mp nd
  obtain rfl := fn.1.2 _ _ _ nf nf'
  obtain ⟨u,v,iu,iv,uv⟩ := ((d i).mp (((all i).mp ic).2 n nw D du nd)).2
  have ff := (words f).mp (ba f (fn.output_mem_of_pairMember nf))
  obtain rfl := (fn0_function_l K ff).1.2 _ _ _ ix iv
  have gg := (words g).mp (ba g (fn.output_mem_of_pairMember mg))
  exact low u ((y u).mpr ⟨(gg.bound_l iu).2,m,mw,g,mg,iu⟩) uv

#print axioms gh_nu_eq_iff
#print axioms gh_nu_wf
end UltimateL.Intro.RankMarker
