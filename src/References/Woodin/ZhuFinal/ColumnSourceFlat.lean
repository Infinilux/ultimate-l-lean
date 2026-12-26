import ColumnCapsuleDown
import UltimateL_WoodinGHSteelTrangParameterCarrier
import UltimateL_WoodinGHMarkedMap
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate PlaceMore / placeMore_m (w R f g F a r y) in M using Z.1 :=
  ⟪(∃ t ∈ R, GhCodePair(w,f,g,t,f,r) ∧ rd_entry0_sat_l(t,y,F)) ∨
    ((¬ ∃ t ∈ R, GhCodePair(w,f,g,t,f,r)) ∧ y = a)⟫

theorem extend_transitive_named {w R f g T F a : M.Domain}
    (real : Baire_d I w R) (idx : Kc_index_d I w f g)
    (tr : M.TransitiveSet T) (af : M.MemberSubset a T)
    (fn : M.IsSetFunctionFromTo I F R T) (onto : M.IsSetSurjectiveOnto I F R T) :
    ∃ T' F', M.TransitiveSet T' ∧ M.MemberSubset T T' ∧ M.mem a T' ∧
      M.IsSetFunctionFromTo I F' R T' ∧ M.IsSetSurjectiveOnto I F' R T' := by
  have ne := gh_index_distinct Z real.1 idx
  have rf x (xr : M.mem x R) := fn0_of_function_l K ((real.2 x).mp xr)
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  obtainₛ U,single := ⟪{a,a}⟫
  obtainₛ T',union := ⟪T ∪ U⟫
  have sub : M.MemberSubset T T' := fun y yt => (union y).mpr (.inl yt)
  have new : M.mem a T' := (union a).mpr (.inr ((single a).mpr (.inl rfl)))
  have tr' : M.TransitiveSet T' := by
    intro b bt y yb
    rcases (union b).mp bt with old|one
    · exact sub y (tr b old y yb)
    · have eq := ((single b).mp one).elim id id
      exact sub y (af y (eq ▸ yb))
  obtainₛ (point) F',fn',law := ⟪r ∈ R ↦ y ∈ T' | PlaceMore(w,R,f,g,F,a,r,y)⟫ using I
  case value =>
    intro r _
    by_cases hit : ∃ t, M.mem t R ∧ GhCodePair w f g t f r
    · obtain ⟨t,tr',tp⟩ := hit
      obtain ⟨y,yt,ty⟩ := fn.2.2 t tr'
      refine ⟨y,sub y yt,.inl ⟨t,tr',tp,ty⟩,?_⟩
      rintro v (⟨t',tr'',tp',tv⟩|⟨no,_⟩)
      · obtain rfl := (gh_codePair_inj Z idx (rf t tr') idx.fst (rf t' tr'') idx.fst tp tp').1
        exact fn.1.2 t y v ty tv
      · exact (no ⟨t,tr',tp⟩).elim
    · exact ⟨a,new,.inr ⟨hit,fun _ => Iff.rfl⟩,fun v h => h.elim (fun ⟨t,tr',tp,_⟩ => (hit ⟨t,tr',tp⟩).elim)
          (fun h' => (Z.1.eq_of_same_members _ _ h'.2).symm)⟩
  refine ⟨T',F',tr',sub,new,fn',?_⟩
  intro y yt
  rcases (union y).mp yt with old|one
  · obtain ⟨t,tr',ty⟩ := onto y old
    obtain ⟨r,rr⟩ := gh_codePair_exists Z real.1 idx (rf t tr') idx.fst
    have rR := (real.2 r).mpr (fn0_function_l K rr.1)
    exact ⟨r,rR,(law r y).mpr ⟨rR,.inl ⟨t,tr',rr,ty⟩⟩⟩
  · obtain rfl : y=a := ((single y).mp one).elim id id
    obtain ⟨r,rp⟩ := gh_codePair_exists Z real.1 idx idx.fst idx.snd
    have rR := (real.2 r).mpr (fn0_function_l K rp.1)
    have no : ¬ ∃ t, M.mem t R ∧ GhCodePair w f g t f r := by
      rintro ⟨t,tR,tp⟩
      exact ne (gh_codePair_inj Z idx (rf t tR) idx.fst idx.fst idx.snd tp rp).2
    exact ⟨r,rR,(law r _).mpr ⟨rR,.inr ⟨no,fun _ => Iff.rfl⟩⟩⟩

def FlatCapsuleCode (w R f g H B : M.Domain) : Prop :=
  ∃ T P F, M.mem H T ∧ Wc_map_d R P T F ∧
    (∀ a b u v, Rd_entry_d a u F → Rd_entry_d b v F → (Rd_entry_d a b P ↔ M.mem u v)) ∧
    M.MemberSubset B R ∧ ∀ a b, M.mem a R → M.mem b R →
      (Rd_entry_d a b P ↔ ∃ c, GhCodePair w f g a b c ∧ M.mem c B)

theorem named_full_capsule {w R θ x f g E : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I) (dc : Dc_d I w)
    (idx : Kc_index_d I w f g) (th : Theta I R θ)
    (er : M.MemberSubset E R) (pass : GhFixedGoal (M:=M) x f g E R) :
    ∃ H B, GhMarkedCapsule (M:=M) H R x f g ∧ FlatCapsuleCode (M:=M) w R f g H B := by
  obtainₛ N,nr := ⟪y ∈ R | y ∉ E⟫
  obtainₛ H,hr := ⟪{E,N}⟫
  have ns : M.MemberSubset N R := fun y yn => ((nr y).mp yn).1
  have marked : GhMarkedCapsule (M:=M) H R x f g :=
    ⟨E,(hr E).mpr (.inl rfl),N,(hr N).mpr (.inr rfl),er,ns,fun y yr => (nr y).trans (and_iff_right yr),pass⟩
  obtain ⟨T,_,rs,P₀,F,_,_,wf,_⟩ := gh_steel_trang_real_parameter_carrier Z real ad dc th idx
  have fn := fn0_function_l K wf.function
  obtain ⟨T₁,F₁,t₁,s₁,m₁,f₁,o₁⟩ := extend_transitive_named Z real idx wf.transitive
      (a:=E) (fun y ye => rs y (er y ye)) fn wf.onto
  obtain ⟨T₂,F₂,t₂,s₂,m₂,f₂,o₂⟩ := extend_transitive_named Z real idx t₁
      (a:=N) (fun y yn => s₁ y (rs y (ns y yn))) f₁ o₁
  have hs : M.MemberSubset H T₂ := fun y yh =>
    ((hr y).mp yh).elim (fun eq => eq ▸ s₂ E m₁) (fun eq => eq ▸ m₂)
  obtain ⟨T₃,F₃,t₃,_,hh,f₃,o₃⟩ := extend_transitive_named Z real idx t₂ hs f₂ o₂
  obtain ⟨B,P,br,_,read,ed,wf'⟩ := gh_forward_code Z real idx t₃ f₃ o₃
  exact ⟨H,B,marked,T₃,P,F₃,hh,wf',ed,br,fun a b ar bR => (read a b).trans
    (and_iff_right ar |>.trans (and_iff_right bR))⟩
#print axioms named_full_capsule
end UltimateL.RouteCol
