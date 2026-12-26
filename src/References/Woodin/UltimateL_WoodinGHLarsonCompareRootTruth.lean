import UltimateL_WoodinGHLarsonCompareGateTruth

/-! Exact value of the comparison root. The two substituted
evaluations are at the same input real and the pair gate compares
their true ordinal values, including the original default ω. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_option maxHeartbeats 2700000 in
theorem gh_larson_cmp_root_values
    {t : Env M 8} {w B δ Words Q H₀ H₁ L F₀ F₁ X H L' F' x V : M.Domain}
    (bo : M.IsOrdinal B) (od : M.IsOrdinal δ)
    (inB : ∀ i, M.mem (t.bound i) B) (inj : Function.Injective t.bound)
    (zδ : M.mem (t.bound 0) δ) (oneδ : M.mem (t.bound 1) δ)
    (g : GhLarsonCmpCircuit Z t w B δ Words Q H₀ H₁ L F₀ F₁ X H L' F')
    (ev : Bsem_d I X H L' F' x V) :
    GhLarsonCmpTruth Z V (t.bound 7) (t.bound 0) (t.bound 0) ↔
      ∃ i, M.mem i δ ∧ ∃ j, M.mem j δ ∧ M.mem i j ∧
        GhLarsonCmpTruth Z V (t.bound 4) (t.bound 0) i ∧
        GhLarsonCmpTruth Z V (t.bound 4) (t.bound 1) j := by
  have teq a b : t.bound a=t.bound b ↔ a=b := ⟨fun h => inj h,congrArg t.bound⟩
  have negVal s (sd : M.mem s δ) i (id : M.mem i δ) :
      GhLarsonCmpTruth Z V (t.bound 5) s i ↔ ¬ GhLarsonCmpTruth Z V (t.bound 4) s i := by
    have h := gh_larson_cmp_gate_truth Z bo od inB inj g ev (l:=5) (by decide) sd id
    simp [GhLarsonCmpNegative,GhLarsonCmpEq] at h
    refine h.trans (not_congr ⟨?_,?_⟩)
    · rintro ⟨k,kb,a,ad,b,bd,wire,val⟩
      have view : k=t.bound 4 ∧ a=s ∧ b=i := by simpa [GhLarsonCmpWire,GhLarsonCmpEq,teq] using wire
      obtain ⟨rfl,rfl,rfl⟩ := view
      exact val
    · intro v
      exact ⟨t.bound 4,inB 4,s,sd,i,id,(by simp [GhLarsonCmpWire,GhLarsonCmpEq,teq]),v⟩
  have pair i j (id : M.mem i δ) (jd : M.mem j δ) (ij : M.mem i j) :
      GhLarsonCmpTruth Z V (t.bound 6) i j ↔
        GhLarsonCmpTruth Z V (t.bound 4) (t.bound 0) i ∧
        GhLarsonCmpTruth Z V (t.bound 4) (t.bound 1) j := by
    have h := gh_larson_cmp_gate_truth Z bo od inB inj g ev (l:=6) (by decide) id jd
    simp [GhLarsonCmpNegative,GhLarsonCmpEq] at h
    have kids :
        GhLarsonCmpChild Z t w B δ H₀ H₁ Q V (t.bound 6) i j ↔
          GhLarsonCmpTruth Z V (t.bound 5) (t.bound 0) i ∨
          GhLarsonCmpTruth Z V (t.bound 5) (t.bound 1) j := by
      constructor
      · rintro ⟨k,kb,a,ad,b,bd,wire,val⟩
        have view : k=t.bound 5 ∧ (a=t.bound 0 ∧ b=i ∨ a=t.bound 1 ∧ b=j) := by
          simpa [GhLarsonCmpWire,GhLarsonCmpEq,teq,ij] using wire
        obtain ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := view
        · exact .inl val
        · exact .inr val
      · rintro (v|v)
        · exact ⟨t.bound 5,inB 5,t.bound 0,zδ,i,id,(by simp [GhLarsonCmpWire,GhLarsonCmpEq,teq,ij]),v⟩
        · exact ⟨t.bound 5,inB 5,t.bound 1,oneδ,j,jd,(by simp [GhLarsonCmpWire,GhLarsonCmpEq,teq,ij]),v⟩
    refine (h.trans (not_congr kids)).trans ?_
    rw [negVal _ zδ _ id,negVal _ oneδ _ jd]
    exact ⟨fun hh => ⟨Classical.byContradiction (fun h => hh (.inl h)),
      Classical.byContradiction (fun h => hh (.inr h))⟩,
      fun ⟨hi,hj⟩ h => h.elim (fun hi' => hi' hi) (fun hj' => hj' hj)⟩
  have h := gh_larson_cmp_gate_truth Z bo od inB inj g ev (l:=7) (by decide) zδ zδ
  simp [GhLarsonCmpNegative,GhLarsonCmpEq,teq] at h
  refine h.trans ⟨?_,?_⟩
  · rintro ⟨k,kb,a,ad,b,bd,wire,val⟩
    have view : k=t.bound 6 ∧ M.mem a b := by simpa [GhLarsonCmpWire,GhLarsonCmpEq,teq] using wire
    obtain ⟨rfl,ab⟩ := view
    exact ⟨a,ad,b,bd,ab,(pair a b ad bd ab).mp val⟩
  · rintro ⟨i,id,j,jd,ij,vi,vj⟩
    exact ⟨t.bound 6,inB 6,i,id,j,jd,by simpa [GhLarsonCmpWire,GhLarsonCmpEq,teq] using ij,
      (pair i j id jd ij).mpr ⟨vi,vj⟩⟩

theorem gh_larson_cmp_hit_read
    {δ Words T G L F Q y V V' k s i : M.Domain}
    (row : GhLocalBooleanRow (M:=M) δ Words T G L F Q)
    (sub : M.MemberSubset T δ) (ev : Bsem_d I T G L F y V)
    (agree : ∀ b, M.mem b T → (GhLarsonCmpTruth Z V' k s b ↔ M.mem b V)) :
    GhLarsonCmpSideRead.Hit Z δ Q V' k s i ↔ GhBooleanRowHit Z T G L F Q y i := by
  have typed {b} (e : Rd_entry_d i b Q) : M.mem b T := by
    obtain ⟨u,iu,uq⟩ := e
    obtain ⟨j,jd,a,at',jp⟩ := row.table u uq
    exact (I.injective iu jp).2 ▸ at'
  constructor
  · rintro ⟨b,_,ib,h⟩
    exact ⟨V,ev,b,(agree b (typed ib)).mp h,ib⟩
  · rintro ⟨W,ew,b,bw,ib⟩
    obtain ⟨_,_,u⟩ := bsem_exists_unique_l I Z row.graph.wf L F y
    have eq := (u W ew).trans (u V ev).symm
    have bt := typed ib
    exact ⟨b,sub b bt,ib,(agree b bt).mpr (eq ▸ bw)⟩

set_option maxHeartbeats 5500000 in
theorem gh_larson_cmp_root_prefix_less
    {t : Env M 8} {w B δ Words Q T G L F C D H₀ H₁ F₀ F₁ X H L' F' x V : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d I w w Words)
    (xf : M.IsSetFunctionFromTo I x w w)
    (bo : M.IsOrdinal B) (od : M.IsOrdinal δ)
    (inB : ∀ i, M.mem (t.bound i) B) (inj : Function.Injective t.bound)
    (zδ : M.mem (t.bound 0) δ) (oneδ : M.mem (t.bound 1) δ)
    (row : GhLocalBooleanRow (M:=M) δ Words T G L F Q)
    (s₀ : GhLarsonPrefixSubGraph (M:=M) Words C T G L F H₀ F₀)
    (s₁ : GhLarsonPrefixSubGraph (M:=M) Words D T G L F H₁ F₁)
    (g : GhLarsonCmpCircuit Z t w B δ Words Q H₀ H₁ L F₀ F₁ X H L' F')
    (ev : Bsem_d I X H L' F' x V) :
    GhLarsonCmpTruth Z V (t.bound 7) (t.bound 0) (t.bound 0) ↔ GhPrefixLess Z w δ Words T G L F Q C D x := by
  obtain ⟨y,yout⟩ := gh_prefix_output_exists Z Words C x
  obtain ⟨z,zout⟩ := gh_prefix_output_exists Z Words D x
  have labels a s (_ : M.mem a T) (as' : Rd_entry_d a s F) : M.mem s Words := by
    obtain ⟨p,aps,pm⟩ := as'
    obtain ⟨b,_,s',sb,ps'⟩ := row.graph.labels p pm
    exact (I.injective aps ps').2 ▸ sb
  have localValue {C₀ Hs Fs y : M.Domain} {s : M.Domain}
      (sd : M.mem s δ) (out : GhPrefixOutput (M:=M) Words C₀ x y)
      (sg : GhLarsonPrefixSubGraph (M:=M) Words C₀ T G L F Hs Fs)
      (side : (s=t.bound 0 ∧ Hs=H₀ ∧ Fs=F₀) ∨ (s=t.bound 1 ∧ Hs=H₁ ∧ Fs=F₁)) :
      ∀ i, M.mem i δ → (GhLarsonCmpTruth Z V (t.bound 4) s i ↔ GhBooleanRowValue Z w δ T G L F Q y i) := by
    obtain ⟨Vy,ey,_⟩ := bsem_exists_unique_l I Z row.graph.wf L F y
    have wfs := gh_larson_prefix_subgraph_wf row.graph.wf sg
    obtain ⟨Vs,es,_⟩ := bsem_exists_unique_l I Z wfs L Fs x
    have copy := gh_larson_cmp_copy_truth Z bo od inB inj sd g side row.graph.nodes wfs
      (fun a b ab => ⟨((sg.edge a b).mp ab).1,((sg.edge a b).mp ab).2.1⟩)
      (fun a u au => ((sg.label a u).mp au).2.1) es ev
    have trans := gh_larson_prefix_subgraph_truth Z hw fs xf out row.graph.wf labels sg ey es
    have hit i := gh_larson_cmp_hit_read Z (i:=i) row row.graph.nodes ey
      (fun a at' => (copy a at').trans (trans a at'))
    intro i id
    exact (GhLarsonCmpSideRead.value Z bo od inB inj zδ g ev sd id).trans
      (or_congr (and_congr (hit i) (forall_congr' fun j => imp_congr_right fun _ => not_congr (hit j)))
        (and_congr_right fun _ => forall_congr' fun j => imp_congr_right fun _ => not_congr (hit j)))
  have yval := localValue zδ yout s₀ (.inl ⟨rfl,rfl,rfl⟩)
  have zval := localValue oneδ zout s₁ (.inr ⟨rfl,rfl,rfl⟩)
  refine (gh_larson_cmp_root_values Z bo od inB inj zδ oneδ g ev).trans ⟨?_,?_⟩
  · rintro ⟨i,id,j,jd,ij,vi,vj⟩
    exact ⟨y,z,yout,zout,i,id,j,jd,ij,(yval i id).mp vi,(zval j jd).mp vj⟩
  · rintro ⟨a,b,ya,zb,i,id,j,jd,ij,vi,vj⟩
    obtain rfl := gh_prefix_output_unique Z yout ya
    obtain rfl := gh_prefix_output_unique Z zout zb
    exact ⟨i,id,j,jd,ij,(yval i id).mpr vi,(zval j jd).mpr vj⟩

#print axioms gh_larson_cmp_root_values
#print axioms gh_larson_cmp_root_prefix_less
end UltimateL.Intro.RankMarker
