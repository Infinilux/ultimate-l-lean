import UltimateL_WoodinGHLarsonCompareCopyTruth

/-! Read the first-hit/default/value layers of the same circuit.
Every child assertion refers to a real node of the actual grid. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

def GhLarsonCmpChild (t : Env M 8) (w B δ H₀ H₁ Q V l c d : M.Domain) : Prop :=
  ∃ k, M.mem k B ∧ ∃ a, M.mem a δ ∧ ∃ b, M.mem b δ ∧
    GhLarsonCmpWire (M:=M) t w δ H₀ H₁ Q k a b l c d ∧ GhLarsonCmpTruth Z V k a b

theorem gh_larson_cmp_children_iff
    {t : Env M 8} {w B δ Words Q H₀ H₁ L F₀ F₁ X H L' F' V l c d p : M.Domain}
    (g : GhLarsonCmpCircuit Z t w B δ Words Q H₀ H₁ L F₀ F₁ X H L' F')
    (lb : M.mem l B) (cd : M.mem c δ) (dd : M.mem d δ) (pab : GhLarsonCmpAddress Z l c d p) :
    (∃ q, M.mem q X ∧ Rd_entry_d q p H ∧ M.mem q V) ↔
      GhLarsonCmpChild Z t w B δ H₀ H₁ Q V l c d := by
  constructor
  · rintro ⟨q,_,qp,qv⟩
    obtain ⟨k,kb,a,ad,b,bd,l',_,c',_,d',_,qab,pc',wire⟩ := (g.edges q p).mp qp
    obtain ⟨rfl,rfl,rfl⟩ := gh_larson_cmp_address_inj Z pab pc'
    exact ⟨k,kb,a,ad,b,bd,wire,q,qv,qab⟩
  · rintro ⟨k,kb,a,ad,b,bd,wire,q,qv,qab⟩
    exact ⟨q,(g.grid q).mpr ⟨k,kb,a,ad,b,bd,qab⟩,
      (g.edgeAt Z kb ad bd lb cd dd qab pab).mpr wire,qv⟩

theorem gh_larson_cmp_gate_truth
    {t : Env M 8} {w B δ Words Q H₀ H₁ L F₀ F₁ X H L' F' x V c d : M.Domain}
    (bo : M.IsOrdinal B) (od : M.IsOrdinal δ)
    (inB : ∀ i, M.mem (t.bound i) B) (inj : Function.Injective t.bound)
    (g : GhLarsonCmpCircuit Z t w B δ Words Q H₀ H₁ L F₀ F₁ X H L' F')
    (ev : Bsem_d I X H L' F' x V)
    {l : Fin 8} (l0 : l≠0) (cd : M.mem c δ) (dd : M.mem d δ) :
    GhLarsonCmpTruth Z V (t.bound l) c d ↔
      (GhLarsonCmpNegative (M:=M) t L (t.bound l) d ∧ ¬ GhLarsonCmpChild Z t w B δ H₀ H₁ Q V (t.bound l) c d) ∨
      (¬ GhLarsonCmpNegative (M:=M) t L (t.bound l) d ∧ GhLarsonCmpChild Z t w B δ H₀ H₁ Q V (t.bound l) c d) := by
  obtain ⟨p,pc⟩ := gh_larson_cmp_address_exists Z (bo.mem (inB l)) (od.mem cd) (od.mem dd)
  have pn := (g.grid p).mpr ⟨t.bound l,inB l,c,cd,d,dd,pc⟩
  have neg := g.negativeAt Z (inB l) cd dd pc
  have none : ¬ ∃ u, Rd_entry_d p u F' := by
    rintro ⟨u,pu⟩
    exact l0 (inj ((g.labelAt Z (inB l) cd dd pc).mp pu).2.1)
  have lit : ¬ Blit_d I F' x p := fun ⟨u,pu,_⟩ => none ⟨u,pu⟩
  have uni : Buni_d I L' F' p ↔ ¬ GhLarsonCmpNegative (M:=M) t L (t.bound l) d :=
    ⟨fun h => (not_congr neg).mp h.1,fun h => ⟨(not_congr neg).mpr h,none⟩⟩
  have child := gh_larson_cmp_children_iff Z g (inB l) cd dd pc (V:=V)
  exact (gh_larson_cmp_truth_at Z pc).trans ((bsem_node_l I ev pn).trans
    ((or_iff_right lit).trans (or_congr (and_congr neg (not_congr child)) (and_congr uni child))))

namespace GhLarsonCmpSideRead
variable {t : Env M 8} {w B δ Words Q H₀ H₁ L F₀ F₁ X H L' F' x V s : M.Domain}
variable (bo : M.IsOrdinal B) (od : M.IsOrdinal δ)
variable (inB : ∀ i, M.mem (t.bound i) B) (inj : Function.Injective t.bound)
variable (zδ : M.mem (t.bound 0) δ)
variable (g : GhLarsonCmpCircuit Z t w B δ Words Q H₀ H₁ L F₀ F₁ X H L' F')
variable (ev : Bsem_d I X H L' F' x V) (sd : M.mem s δ)

def Hit (δ Q V k s i : M.Domain) : Prop :=
  ∃ b, M.mem b δ ∧ Rd_entry_d i b Q ∧ GhLarsonCmpTruth Z V k s b

include g ev bo od inB inj sd in
private theorem negHit {i : M.Domain} (id : M.mem i δ) :
    GhLarsonCmpTruth Z V (t.bound 1) s i ↔ ¬ Hit Z δ Q V (t.bound 0) s i := by
  have teq a b : t.bound a=t.bound b ↔ a=b := ⟨fun h => inj h,congrArg t.bound⟩
  have h := gh_larson_cmp_gate_truth Z bo od inB inj g ev (l:=1) (by decide) sd id
  simp [GhLarsonCmpNegative,GhLarsonCmpEq] at h
  refine h.trans (not_congr ?_)
  constructor
  · rintro ⟨k,kb,a,ad,b,bd,wire,val⟩
    have bits : k=t.bound 0 ∧ a=s ∧ Rd_entry_d i b Q := by
      simpa [GhLarsonCmpWire,GhLarsonCmpEq,teq] using wire
    obtain ⟨rfl,rfl,ib⟩ := bits
    exact ⟨b,bd,ib,val⟩
  · rintro ⟨b,bd,ib,val⟩
    exact ⟨t.bound 0,inB 0,s,sd,b,bd,by simpa [GhLarsonCmpWire,GhLarsonCmpEq,teq] using ib,val⟩

include g ev bo od inB inj sd in
private theorem first {i : M.Domain} (id : M.mem i δ) :
    GhLarsonCmpTruth Z V (t.bound 2) s i ↔
      Hit Z δ Q V (t.bound 0) s i ∧ ∀ j, M.mem j i → ¬ Hit Z δ Q V (t.bound 0) s j := by
  have teq a b : t.bound a=t.bound b ↔ a=b := ⟨fun h => inj h,congrArg t.bound⟩
  have h := gh_larson_cmp_gate_truth Z bo od inB inj g ev (l:=2) (by decide) sd id
  simp [GhLarsonCmpNegative,GhLarsonCmpEq] at h
  have bits : GhLarsonCmpChild Z t w B δ H₀ H₁ Q V (t.bound 2) s i ↔
      GhLarsonCmpTruth Z V (t.bound 1) s i ∨ ∃ j, M.mem j i ∧ Hit Z δ Q V (t.bound 0) s j := by
    constructor
    · rintro ⟨k,kb,a,ad,b,bd,wire,val⟩
      have view : a=s ∧ (k=t.bound 1 ∧ b=i ∨ k=t.bound 0 ∧ ∃ j, M.mem j i ∧ Rd_entry_d j b Q) := by
        simpa [GhLarsonCmpWire,GhLarsonCmpEq,teq] using wire
      obtain ⟨rfl,⟨rfl,rfl⟩|⟨rfl,j,ji,jb⟩⟩ := view
      · exact .inl val
      · exact .inr ⟨j,ji,b,bd,jb,val⟩
    · rintro (n|⟨j,ji,b,bd,jb,bv⟩)
      · refine ⟨t.bound 1,inB 1,s,sd,i,id,?_,n⟩
        simp [GhLarsonCmpWire,GhLarsonCmpEq,teq]
      · refine ⟨t.bound 0,inB 0,s,sd,b,bd,?_,bv⟩
        have existsEarlier : ∃ j, M.mem j i ∧ Rd_entry_d j b Q := ⟨j,ji,jb⟩
        simpa [GhLarsonCmpWire,GhLarsonCmpEq,teq] using existsEarlier
  have n := negHit Z bo od inB inj g ev sd id
  refine (h.trans (not_congr bits)).trans ⟨?_,?_⟩
  · intro h
    exact ⟨Classical.byContradiction (fun no => h (.inl (n.mpr no))),
      fun j ji hit => h (.inr ⟨j,ji,hit⟩)⟩
  · rintro ⟨ih,earlier⟩ (nh|⟨j,ji,jh⟩)
    · exact (n.mp nh) ih
    · exact earlier j ji jh

include g ev bo od inB inj sd zδ in
private theorem none :
    GhLarsonCmpTruth Z V (t.bound 3) s (t.bound 0) ↔
      ∀ j, M.mem j δ → ¬ Hit Z δ Q V (t.bound 0) s j := by
  have teq a b : t.bound a=t.bound b ↔ a=b := ⟨fun h => inj h,congrArg t.bound⟩
  have h := gh_larson_cmp_gate_truth Z bo od inB inj g ev (l:=3) (by decide) sd zδ
  simp [GhLarsonCmpNegative,GhLarsonCmpEq] at h
  have bits : GhLarsonCmpChild Z t w B δ H₀ H₁ Q V (t.bound 3) s (t.bound 0) ↔
      ∃ j, M.mem j δ ∧ Hit Z δ Q V (t.bound 0) s j := by
    constructor
    · rintro ⟨k,kb,a,ad,b,bd,wire,val⟩
      have view : k=t.bound 0 ∧ a=s ∧ ∃ j, M.mem j δ ∧ Rd_entry_d j b Q := by
        simpa [GhLarsonCmpWire,GhLarsonCmpEq,teq] using wire
      obtain ⟨rfl,rfl,j,jd,jb⟩ := view
      exact ⟨j,jd,b,bd,jb,val⟩
    · rintro ⟨j,jd,b,bd,jb,bv⟩
      refine ⟨t.bound 0,inB 0,s,sd,b,bd,?_,bv⟩
      have ex : ∃ j, M.mem j δ ∧ Rd_entry_d j b Q := ⟨j,jd,jb⟩
      simpa [GhLarsonCmpWire,GhLarsonCmpEq,teq] using ex
  exact (h.trans (not_congr bits)).trans
    ⟨fun h j jd jh => h ⟨j,jd,jh⟩,fun h ⟨j,jd,jh⟩ => h j jd jh⟩

include g ev bo od inB inj sd zδ in
theorem value {i : M.Domain} (id : M.mem i δ) :
    GhLarsonCmpTruth Z V (t.bound 4) s i ↔
      (Hit Z δ Q V (t.bound 0) s i ∧ ∀ j, M.mem j i → ¬ Hit Z δ Q V (t.bound 0) s j) ∨
      (i=w ∧ ∀ j, M.mem j δ → ¬ Hit Z δ Q V (t.bound 0) s j) := by
  have teq a b : t.bound a=t.bound b ↔ a=b := ⟨fun h => inj h,congrArg t.bound⟩
  have h := gh_larson_cmp_gate_truth Z bo od inB inj g ev (l:=4) (by decide) sd id
  simp [GhLarsonCmpNegative,GhLarsonCmpEq,teq] at h
  have bits : GhLarsonCmpChild Z t w B δ H₀ H₁ Q V (t.bound 4) s i ↔
      GhLarsonCmpTruth Z V (t.bound 2) s i ∨ (i=w ∧ GhLarsonCmpTruth Z V (t.bound 3) s (t.bound 0)) := by
    constructor
    · rintro ⟨k,kb,a,ad,b,bd,wire,val⟩
      have view : a=s ∧ (k=t.bound 2 ∧ b=i ∨ k=t.bound 3 ∧ b=t.bound 0 ∧ i=w) := by
        simpa [GhLarsonCmpWire,GhLarsonCmpEq,teq] using wire
      obtain ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl,iw⟩⟩ := view
      · exact .inl val
      · exact .inr ⟨iw,val⟩
    · rintro (v|⟨iw,v⟩)
      · refine ⟨t.bound 2,inB 2,s,sd,i,id,?_,v⟩
        simp [GhLarsonCmpWire,GhLarsonCmpEq,teq]
      · exact ⟨t.bound 3,inB 3,s,sd,t.bound 0,zδ,by simpa [GhLarsonCmpWire,GhLarsonCmpEq,teq] using iw,v⟩
  exact (h.trans bits).trans (or_congr (first Z bo od inB inj g ev sd id)
    (and_congr_right fun _ => none Z bo od inB inj zδ g ev sd))
end GhLarsonCmpSideRead

#print axioms gh_larson_cmp_gate_truth
#print axioms GhLarsonCmpSideRead.value
end UltimateL.Intro.RankMarker
