import UltimateL_WoodinGHLocalNameSyntax

/-! Sound deterministic reading of a bounded finite name. Agreement is
proved at the least disagreeing internal rank, not by an external
induction on the number of rows. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w f g R C γ FS G p q s V U n i z y : M.Domain}

include Z in
theorem gh_ln_cell_exists (hw : M.IsOmega w) (idx : Kc_index_d J w f g) (qf : Fn0_d w w q)
    {j : M.Domain} (iw : M.mem i w) (jw : M.mem j w) :
    ∃ a, M.mem a w ∧ GhLNCell w f g q i j a := by
  obtain ⟨h,ph⟩ := oc_pair_exists_l J Z ((hw.isOrdinal K).mem iw) ((hw.isOrdinal K).mem jw)
  have hW := oc_pair_natural_l J Z hw iw jw ph
  obtain ⟨a,aw,ha⟩ := qf.2.1 h hW
  obtain ⟨hi,hj⟩ := (idx.read h i j).mpr ⟨iw,jw,ph⟩
  exact ⟨a,aw,h,hW,hi,hj,ha⟩

include Z in
theorem gh_ln_col_exists (hw : M.IsOmega w) (idx : Kc_index_d J w f g) (qf : Fn0_d w w q)
    (iw : M.mem i w) (k : Nat) : ∃ a, M.mem a w ∧ GhLNCol k w f g q i a := by
  obtain ⟨j,jn⟩ := num_exists_l K k
  have jw := num_mem_l Z.1 hw jn
  obtain ⟨a,aw,ia⟩ := gh_ln_cell_exists Z hw idx qf iw jw
  exact ⟨a,aw,j,jw,jn,ia⟩

include Z in
theorem gh_ln_line_unique (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (qf : Fn0_d w w q) (pf : Fn0_d n γ p)
    (seed : ∀ i a b, Rd_entry_d i a FS → Rd_entry_d i b FS → a = b)
    (stage : ∀ i a b, Rd_entry_d i a G → Rd_entry_d i b G → a = b)
    (left : GhLNLine w f g R C γ FS G p q s V n i z)
    (right : GhLNLine w f g R C γ FS G p q s U n i y)
    (earlier : ∀ j a b, GhLNLower w f g q j i → Rd_entry_d j a V → Rd_entry_d j b U → a = b) :
    z = y := by
  have tag {k l : Nat} (a : GhLNTag k w f g q i) (b : GhLNTag l w f g q i) := gh_ln_tag_unique Z idx qf a b
  rcases left with ⟨t,a,ar,ac,az⟩ | ⟨t,h,_,ih,hz⟩ | ⟨i₁,_,i₂,_,i₃,_,l₁,l₂,l₃,ρ₁,ρ₂,ρ₃,a,_,b,_,c,_,av,bv,cv,op⟩
  · rcases right with ⟨_,a',ar',ac',ay⟩ | ⟨u,_⟩ | ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,op'⟩
    · obtain rfl := gh_ln_payload_unique Z real ar ar' ac ac'
      exact seed a z y az ay
    · exact (Nat.zero_ne_one (tag t u)).elim
    · obtain ⟨k,u,_⟩ := gh_ln_rud_iff.mp op'
      have eq := tag t u
      omega
  · rcases right with ⟨u,_⟩ | ⟨_,h',_,ih',hy⟩ | ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,op'⟩
    · exact (Nat.zero_ne_one (tag u t)).elim
    · obtain rfl := (fn0_function_l K pf).1.2 i h h' ih ih'
      exact stage h z y hz hy
    · obtain ⟨k,u,_⟩ := gh_ln_rud_iff.mp op'
      have eq := tag t u
      omega
  · obtain ⟨k,t,rd⟩ := gh_ln_rud_iff.mp op
    rcases right with ⟨u,_⟩ | ⟨u,_⟩ | ⟨j₁,_,j₂,_,j₃,_,r₁,r₂,r₃,_,_,_,a',_,b',_,c',_,au,bu,cu,op'⟩
    · have eq := tag u t
      omega
    · have eq := tag u t
      omega
    · obtain ⟨l,u,rd'⟩ := gh_ln_rud_iff.mp op'
      obtain rfl := pc_tag_inj_l (Nat.add_right_cancel (tag t u))
      obtain rfl := gh_ln_col_unique Z idx qf l₁ r₁
      obtain rfl := gh_ln_col_unique Z idx qf l₂ r₂
      obtain rfl := gh_ln_col_unique Z idx qf l₃ r₃
      obtain rfl := earlier i₁ a a' ρ₁ av au
      obtain rfl := earlier i₂ b b' ρ₂ bv bu
      obtain rfl := earlier i₃ c c' ρ₃ cv cu
      exact rd_fun_unique_l Z.1 rd rd'

set_predicate GhLNRun / ghLNRun_m (w f g R C γ FS G p q s V n) in M using Z,(ZF.modelsKP Z),Z.1 :=
  ⟪Fn0_d(n,γ,p) ∧ Fn0_d(n,C,V) ∧
    ∀ i ∈ n, ∀ z ∈ C, rd_entry0_sat_l(i,z,V) → GhLNLine(w,f,g,R,C,γ,FS,G,p,q,s,V,n,i,z)⟫

theorem gh_ln_run_delta {d} (w f g R C γ FS G p q s V n : Term d) :
    (ghLNRun_m w f g R C γ FS G p q s V n).IsDelta0 :=
  .conj (fn0_delta_l ..) (.conj (fn0_delta_l ..) (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (gh_ln_line_delta ..)))))

private set_predicate GhLNDisagree / ghLNDisagree_m (w f g q n C V U h) in M :=
  ⟪∃ i ∈ n, GhLNCol[1] (w,f,g,q,i,h) ∧ ∃ y ∈ C, ∃ z ∈ C,
    rd_entry0_sat_l(i,y,V) ∧ rd_entry0_sat_l(i,z,U) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(y,z)⟫

include Z in
theorem gh_ln_run_unique (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (nw : M.mem n w) (qr : M.mem q R)
    (seed : ∀ i a b, Rd_entry_d i a FS → Rd_entry_d i b FS → a = b)
    (stage : ∀ i a b, Rd_entry_d i a G → Rd_entry_d i b G → a = b)
    (left : GhLNRun w f g R C γ FS G p q s V n)
    (right : GhLNRun w f g R C γ FS G p q s U n) :
    ∀ i a b, Rd_entry_d i a V → Rd_entry_d i b U → a = b := by
  let vf := fn0_function_l K left.2.1
  let uf := fn0_function_l K right.2.1
  have qf := fn0_of_function_l K ((real.2 q).mp qr)
  obtainₛ D, read := ⟪h ∈ w | GhLNDisagree(w,f,g,q,n,C,V,U,h)⟫
  have empty : ∀ h, ¬ M.mem h D := by
    intro h bad
    obtain ⟨j,jD,min⟩ := KP.mem_minimal_exists_d K ⟨h,bad⟩
    obtain ⟨_,i,in',rank,a,aC,b,bC,ia,ib,ne⟩ := (read j).mp jD
    apply ne (gh_ln_line_unique Z real idx qf left.1 seed stage
      (left.2.2 i in' a aC ia) (right.2.2 i in' b bC ib) ?_)
    intro i' a' b' lw ia' ib'
    obtain ⟨l,lw,h',_,il,ih',lt⟩ := lw
    obtain rfl := gh_ln_col_unique Z idx qf rank ih'
    apply Classical.byContradiction
    intro no
    exact min l ((read l).mpr ⟨lw,i',vf.input_mem_of_pairMember ia',il,a',vf.output_mem_of_pairMember ia',
      b',uf.output_mem_of_pairMember ib',ia',ib',no⟩) lt
  intro i a b ia ib
  apply Classical.byContradiction
  intro ne
  have in' := vf.input_mem_of_pairMember ia
  have iw := (real.1.isOrdinal K).transitive n nw i in'
  obtain ⟨h,hw,ih⟩ := gh_ln_col_exists Z real.1 idx qf iw 1
  exact empty h ((read h).mpr ⟨hw,i,in',ih,a,vf.output_mem_of_pairMember ia,
    b,uf.output_mem_of_pairMember ib,ia,ib,ne⟩)

set_predicate GhLNRead / ghLNRead_m (w f g R C γ FS G A p r z) in M using Z,(ZF.modelsKP Z),Z.1 :=
  ⟪∃ q ∈ R, ∃ s ∈ R, GhCodePair(w,f,g,q,s,r) ∧ ∃ n ∈ w, ∃ V ∈ A,
    GhLNRun(w,f,g,R,C,γ,FS,G,p,q,s,V,n) ∧
    ∃ j ∈ n, GhLNCol[0] (w,f,g,q,n,j) ∧ rd_entry0_sat_l(j,z,V)⟫

private theorem local_name_pair_delta {n} (w f g x y c : Term n) :
    (ghCodePair_m w f g x y c).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))))

theorem gh_ln_read_delta {d} (w f g R C γ FS G A p r z : Term d) :
    (ghLNRead_m w f g R C γ FS G A p r z).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (local_name_pair_delta ..)
    (.existsMem _ (.existsMem _ (.conj (gh_ln_run_delta ..)
      (.existsMem _ (.conj (gh_ln_col_delta ..) (rd_entry0_delta_l ..))))))))

include Z in
theorem gh_ln_read_unique {A r : M.Domain} (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (seed : ∀ i a b, Rd_entry_d i a FS → Rd_entry_d i b FS → a = b)
    (stage : ∀ i a b, Rd_entry_d i a G → Rd_entry_d i b G → a = b)
    (left : GhLNRead w f g R C γ FS G A p r z)
    (right : GhLNRead w f g R C γ FS G A p r y) : z = y := by
  obtain ⟨q,qr,s,sr,pack,n,nw,V,_,run,j,_,jq,jz⟩ := left
  obtain ⟨q',qr',s',sr',pack',n',_,U,_,run',j',_,jq',jy⟩ := right
  have rf b (br : M.mem b R) := fn0_of_function_l K ((real.2 b).mp br)
  obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf q qr) (rf s sr) (rf q' qr') (rf s' sr') pack pack'
  obtain rfl := run.1.domain_eq_l Z.1 run'.1
  obtain rfl := gh_ln_col_unique Z idx (rf q qr) jq jq'
  exact gh_ln_run_unique Z real idx nw qr seed stage run run' j z y jz jy

theorem gh_ln_read_bound {A r : M.Domain} (read : GhLNRead w f g R C γ FS G A p r z) :
    M.mem z C := by
  obtain ⟨_,_,_,_,_,_,_,_,_,run,_,_,_,zv⟩ := read
  exact (run.2.1.bound_l zv).2

#print axioms gh_ln_line_unique
#print axioms gh_ln_run_unique
#print axioms gh_ln_read_unique
end UltimateL.Intro.RankMarker
