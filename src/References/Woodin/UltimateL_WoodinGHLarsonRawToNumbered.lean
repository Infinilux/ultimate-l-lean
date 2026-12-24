import UltimateL_WoodinGHLarsonAtlasPointRaw
import UltimateL_WoodinGHLarsonNumberedStrong
import UltimateL_WoodinGHLarsonFibreChart

/-! Read a truly ordinal-renumbered fibre in the ambient model. The
same actual real is preserved, not just an equivalent success code. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem gh_larson_value_real_unique {w τ F x y : M.Domain}
    (xf : Fn0_d w w x) (yf : Fn0_d w w y)
    (rx : GhLarsonValueOn w τ F x) (ry : GhLarsonValueOn w τ F y) : x=y :=
  (fn0_function_l K xf).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K yf).1.1
    (fun i a => (rx i a).trans (ry i a).symm)

include Z in
theorem gh_larson_numbered_of_readable
    {w X E α β A P S Q B τ ep er Q' B' τ' Y : M.Domain}
    (raw : GhLarsonReadableChart (M:=M) w X E P Q B τ Y)
    (rel : GhLarsonOrdinalRelabel (M:=M) w α β P S Q B τ ep er Q' B' τ')
    (pf : Fn0_d α P ep) (po : M.IsSetSurjectiveOnto J ep α P)
    (pi : M.IsSetInjective J ep) (ro : M.IsSetSurjectiveOnto J er β S)
    (bd : M.IsDomainOf J S B) (bf' : M.IsSetFunction J B') (bd' : M.IsDomainOf J β B')
    (aA : M.IsUnionOfTwo A α β) (py : M.MemberSubset P Y) :
    GhLarsonNumberedLocal Z w A α Q' B' τ' E := by
  have pA : M.MemberSubset α A := fun i ia => (aA i).mpr (.inl ia)
  have bA : M.MemberSubset β A := fun i ia => (aA i).mpr (.inr ia)
  refine ⟨pA,bf',?_,?_,?_⟩
  · intro i
    exact (aA i).trans (or_congr Iff.rfl (bd' i))
  · intro p i a h
    obtain ⟨q,_,qh⟩ := (rel.name p i a).mp h
    have hq := (raw.name q i a).mp qh
    exact ⟨hq.2.1,hq.2.2.1⟩
  · intro F x xf g v
    obtain ⟨G,gg,xv⟩ := gh_larson_ordinal_filter_to_raw Z rel pf po pi ro bd pA bA py g v
    obtain ⟨y,ye,yf,yv⟩ := raw.sound G gg
    exact (gh_larson_value_real_unique Z xf yf xv yv).symm ▸ ye

include Z in
theorem gh_larson_numbered_point_of_raw_incidence
    {w α β A P S Q B τ ep er Q' B' τ' Y F x T d : M.Domain}
    (rel : GhLarsonOrdinalRelabel (M:=M) w α β P S Q B τ ep er Q' B' τ')
    (pf : Fn0_d α P ep) (po : M.IsSetSurjectiveOnto J ep α P) (rf : Fn0_d β S er)
    (pA : M.MemberSubset α A) (py : M.MemberSubset P Y) (sy : M.MemberSubset S Y)
    (g : GhLarsonFilterOn P Q B Y F) (v : GhLarsonValueOn w τ F x)
    (point : ∀ p, M.mem p F ↔ M.mem p P ∧ M.mem x p)
    (incidence : ∀ i, Rd_entry_d d i T ↔ ∃ p, Rd_entry_d i p ep ∧ M.mem x p)
    (digit : ∀ p n m, GhLarsonNamePair τ p n m → M.mem n w) :
    GhLarsonLocalCodePoint (M:=M) A α Q' B' τ' T x d := by
  obtain ⟨G,gg,gv,read⟩ := gh_larson_raw_filter_to_ordinal_with_points Z rel pf po rf pA py sy g v
  have r i : Rd_entry_d d i T ↔ M.mem i G := by
    refine (incidence i).trans ⟨?_,?_⟩
    · rintro ⟨p,ip,xp⟩
      obtain ⟨ia,pp⟩ := pf.bound_l ip
      exact (read i).mpr ⟨ia,p,(point p).mpr ⟨pp,xp⟩,ip⟩
    · intro ig
      obtain ⟨_,p,pf',ip⟩ := (read i).mp ig
      exact ⟨p,ip,((point p).mp pf').2⟩
  refine gh_larson_local_code_point_of_filter gg gv r pA ?_ ?_
  · intro i j ij
    obtain ⟨p,q,ip,jq,pq⟩ := (rel.order i j).mp ij
    exact (pf.bound_l jq).1
  · intro p n m np
    obtain ⟨q,_,nq⟩ := (rel.name p n m).mp np
    exact digit q n m nq

#print axioms gh_larson_value_real_unique
#print axioms gh_larson_numbered_of_readable
#print axioms gh_larson_numbered_point_of_raw_incidence
end UltimateL.Intro.RankMarker
