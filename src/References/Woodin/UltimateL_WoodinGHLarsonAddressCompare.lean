import UltimateL_WoodinGHLarsonRestrictedAddresses

/-! Over the same degree measure, narrowing the local ordinal bounds
does not increase the true ordinal-address type. The comparison is an
actual native order embedding, even if different ambient target
ordinals were used to build the two sets of representatives. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private set_predicate GhVarAddressLowers / ghVarAddressLowers_m (T a) in M :=
  ⟪∃ b ∈ a, rd_entry0_sat_l(a,b,T)⟫

theorem gh_var_ordinal_embedding_subset {α β T : M.Domain}
    (ao : M.IsOrdinal α) (bo : M.IsOrdinal β)
    (fn : M.IsSetFunctionFromTo J T α β)
    (strict : ∀ a b c d, Rd_entry_d a c T → Rd_entry_d b d T → M.mem a b → M.mem c d) :
    M.MemberSubset α β := by
  obtainₛ Bad,read := ⟪a ∈ α | GhVarAddressLowers(T,a)⟫
  have none : ∀ a, ¬ M.mem a Bad := by
    intro a bad
    obtain ⟨i,ib,first⟩ := ao.least_eq_l Z.1 (fun x xb => ((read x).mp xb).1) ⟨a,bad⟩
    obtain ⟨ia,j,ji,ij⟩ := (read i).mp ib
    have ja := ao.transitive i ia j ji
    obtain ⟨l,_,jl⟩ := fn.2.2 j ja
    have lj := strict j i l j jl ij ji
    rcases first j ((read j).mpr ⟨ja,l,lj,jl⟩) with eq|lt
    · exact KP.mem_irrefl_d K i (eq ▸ ji)
    · exact KP.mem_irrefl_d K i ((ao.mem ia).transitive j ji i lt)
  intro a aa
  obtain ⟨b,bb,ab⟩ := fn.2.2 a aa
  rcases KP.ordinal_trichotomy_l K (ao.mem aa) (bo.mem bb) with rfl|lt|gt
  · exact bb
  · exact bo.transitive b bb a lt
  · exact (none a ((read a).mpr ⟨aa,b,gt,ab⟩)).elim

theorem gh_var_address_embed_included
    {D U κ₁ κ₂ H₁ H₂ α β p q : M.Domain}
    (left : GhVarOrdinalAddress Z D U κ₁ H₁ α p)
    (right : GhVarOrdinalAddress Z D U κ₂ H₂ β q)
    (κsub : M.MemberSubset κ₁ κ₂) (sub : M.MemberSubset H₁ H₂) :
    ∃ T, M.IsSetInjectionFromTo J T α β ∧
      (∀ a b, Rd_entry_d a b T ↔ M.mem a α ∧ GhVarAddressPair (M:=M) p q a b) ∧
      (∀ a b c d, Rd_entry_d a c T → Rd_entry_d b d T → (M.mem a b ↔ M.mem c d)) ∧
      M.MemberSubset α β := by
  obtainₛ (point) T,tf,read := ⟪a ∈ α ↦ b ∈ β | GhVarAddressPair(p,q,a,b)⟫ using J
  case value =>
    intro a aa
    obtain ⟨f,fh,fa⟩ := left.onto a aa
    obtain ⟨b,bb,fb⟩ := right.function.2.2 f (sub f fh)
    refine ⟨b,bb,⟨f,fa,fb⟩,?_⟩
    rintro c ⟨g,ga,gc⟩
    obtain ⟨A,au,h⟩ := (left.read f g a a fa ga).1.mp rfl
    refine (right.read f g b c fb gc).1.mpr ⟨A,au,fun d da => ?_⟩
    obtain ⟨x,xk,dx,dy⟩ := h d da
    exact ⟨x,κsub x xk,dx,dy⟩
  have strict a b c d (ac : Rd_entry_d a c T) (bd : Rd_entry_d b d T) :
      M.mem a b ↔ M.mem c d := by
    obtain ⟨_,f,fa,fc⟩ := (read a c).mp ac
    obtain ⟨_,g,gb,gd⟩ := (read b d).mp bd
    exact ((left.read f g a b fa gb).2).trans ((right.read f g c d fc gd).2).symm
  refine ⟨T,⟨tf,?_⟩,read,strict,gh_var_ordinal_embedding_subset Z left.ordinal right.ordinal tf
    (fun a b c d ac bd => (strict a b c d ac bd).mp)⟩
  intro a b c ac bc
  rcases left.ordinal.compare_eq_l Z.1 (tf.input_mem_of_pairMember ac)
      (tf.input_mem_of_pairMember bc) with e|ab|ba
  · exact e
  · exact (KP.mem_irrefl_d K c ((strict a b c c ac bc).mp ab)).elim
  · exact (KP.mem_irrefl_d K c ((strict b a c c bc ac).mp ba)).elim

theorem gh_var_address_family_mono
    {D U Good κ₁ κ₂ W₂ V₁ V₂ f : M.Domain}
    (base : FilterZF.Base_d (ℳ:=M) D U) (gu : M.mem Good U)
    (big : Fn0_d D W₂ V₂)
    (κsub : M.MemberSubset κ₁ κ₂)
    (narrow : ∀ d, M.mem d Good → ∀ A B, Rd_entry_d d A V₁ → Rd_entry_d d B V₂ → M.MemberSubset A B)
    (ff : Fn0_d D κ₁ f) (support : GhVarAddressLarge (M:=M) U V₁ f) :
    Fn0_d D κ₂ f ∧ GhVarAddressLarge (M:=M) U V₂ f := by
  obtain ⟨A,au,hit⟩ := support
  obtain ⟨R,ru,ra,rg⟩ := base.meet A Good au gu
  refine ⟨ff.mono_target_l κsub,R,ru,fun d dr => ?_⟩
  obtain ⟨X,x,dX,dx,h⟩ := hit d (ra d dr)
  obtain ⟨Y,_,dY⟩ := big.2.1 d (base.bounds R ru d dr)
  exact ⟨Y,x,dY,dx,narrow d (rg d dr) X Y dX dY x h⟩

theorem gh_var_address_compare_bound
    {D U Good κ₁ κ₂ W₂ V₁ V₂ H₁ H₂ α β p q : M.Domain}
    (base : FilterZF.Base_d (ℳ:=M) D U) (gu : M.mem Good U)
    (big : Fn0_d D W₂ V₂)
    (κsub : M.MemberSubset κ₁ κ₂)
    (narrow : ∀ d, M.mem d Good → ∀ A B, Rd_entry_d d A V₁ → Rd_entry_d d B V₂ → M.MemberSubset A B)
    (leftF : ∀ f, M.mem f H₁ ↔ Fn0_d D κ₁ f ∧ GhVarAddressLarge (M:=M) U V₁ f)
    (rightF : ∀ f, M.mem f H₂ ↔ Fn0_d D κ₂ f ∧ GhVarAddressLarge (M:=M) U V₂ f)
    (left : GhVarOrdinalAddress Z D U κ₁ H₁ α p)
    (right : GhVarOrdinalAddress Z D U κ₂ H₂ β q) :
    M.MemberSubset α β := by
  have sub : M.MemberSubset H₁ H₂ := fun f fh =>
    let h := (leftF f).mp fh
    (rightF f).mpr (gh_var_address_family_mono base gu big κsub narrow h.1 h.2)
  obtain ⟨_,_,_,_,le⟩ := gh_var_address_embed_included Z left right κsub sub
  exact le

theorem gh_var_address_compare_ordinal
    {D U Good κ₁ κ₂ W₂ V₁ V₂ H₁ H₂ α β p q θ : M.Domain}
    (base : FilterZF.Base_d (ℳ:=M) D U) (gu : M.mem Good U)
    (big : Fn0_d D W₂ V₂)
    (κsub : M.MemberSubset κ₁ κ₂)
    (narrow : ∀ d, M.mem d Good → ∀ A B, Rd_entry_d d A V₁ → Rd_entry_d d B V₂ → M.MemberSubset A B)
    (leftF : ∀ f, M.mem f H₁ ↔ Fn0_d D κ₁ f ∧ GhVarAddressLarge (M:=M) U V₁ f)
    (rightF : ∀ f, M.mem f H₂ ↔ Fn0_d D κ₂ f ∧ GhVarAddressLarge (M:=M) U V₂ f)
    (left : GhVarOrdinalAddress Z D U κ₁ H₁ α p)
    (right : GhVarOrdinalAddress Z D U κ₂ H₂ β q)
    (ord : M.IsOrdinal θ) (bθ : M.mem β θ) :
    M.mem α θ :=
  KP.ordinal_mem_transitive_of_subset_l K left.ordinal right.ordinal
    (gh_var_address_compare_bound Z base gu big κsub narrow leftF rightF left right) ord.transitive bθ

/-- The earlier public strong-code interface can give just the literal
still-surjective product for the narrow chart. No extra saturated
family has to be returned to compare with a wider chart. -/
theorem gh_var_address_compare_literal
    {D U Good κ₁ κ₂ W₂ V₁ V₂ H₁ H₂ α β p q θ : M.Domain}
    (base : FilterZF.Base_d (ℳ:=M) D U) (gu : M.mem Good U)
    (big : Fn0_d D W₂ V₂)
    (κsub : M.MemberSubset κ₁ κ₂)
    (narrow : ∀ d, M.mem d Good → ∀ A B, Rd_entry_d d A V₁ → Rd_entry_d d B V₂ → M.MemberSubset A B)
    (leftF : ∀ f, M.mem f H₁ ↔ Fn0_d D κ₁ f ∧ GhVarAddressEvery (M:=M) D V₁ f)
    (rightF : ∀ f, M.mem f H₂ ↔ Fn0_d D κ₂ f ∧ GhVarAddressLarge (M:=M) U V₂ f)
    (left : GhVarOrdinalAddress Z D U κ₁ H₁ α p)
    (right : GhVarOrdinalAddress Z D U κ₂ H₂ β q)
    (ord : M.IsOrdinal θ) (bθ : M.mem β θ) :
    M.mem α θ := by
  have sub : M.MemberSubset H₁ H₂ := fun f fh =>
    let h := (leftF f).mp fh
    (rightF f).mpr (gh_var_address_family_mono base gu big κsub narrow h.1 ⟨D,base.top,h.2⟩)
  obtain ⟨_,_,_,_,le⟩ := gh_var_address_embed_included Z left right κsub sub
  exact KP.ordinal_mem_transitive_of_subset_l K left.ordinal right.ordinal le ord.transitive bθ

theorem gh_var_address_nonempty_of_literal
    {D U κ z W V H X q : M.Domain}
    (bounds : GhVarAddressBound (M:=M) D W V κ z)
    (read : ∀ f, M.mem f H ↔ Fn0_d D κ f ∧ GhVarAddressEvery (M:=M) D V f)
    (qdata : GhVarOrdinalAddress Z D U κ H X q) : ∃ a, M.mem a X := by
  obtain ⟨f,fn,hit⟩ := gh_var_address_const Z bounds
  obtain ⟨a,ax,_⟩ := qdata.function.2.2 f ((read f).mpr ⟨fn,hit⟩)
  exact ⟨a,ax⟩

#print axioms gh_var_ordinal_embedding_subset
#print axioms gh_var_address_embed_included
#print axioms gh_var_address_compare_bound
#print axioms gh_var_address_compare_ordinal
#print axioms gh_var_address_compare_literal
#print axioms gh_var_address_nonempty_of_literal
end UltimateL.Intro.RankMarker
