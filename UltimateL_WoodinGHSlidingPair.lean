import UltimateL_WoodinGHSlidingBits
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

variable {f g : M.Domain}
variable {I α ζ V θ ν ξ τ δ : M.Domain}
variable {o v : M.Domain}


variable {p' r' n' Y' : M.Domain}
variable (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (zw : M.mem z w) (ow : M.mem o w) (ew : M.mem e w)
    (zo : z ≠ o) (ze : z ≠ e) (oe : o ≠ e)
    (rr : M.mem r R) (rs : M.mem r' R)
    (pow : GhSlidingPower (M:=M) R U P)


set_predicate GhWideAlign / ghWideAlign_m (n P D ζ p Y H F) in M :=
  ⟪Fn0_d(n,D,p) ∧ Fn0_d(n,P,Y) ∧
    ∀ i ∈ n, ∃ d ∈ D, ∃ a ∈ ζ, ∃ B ∈ P,
      rd_entry0_sat_l(i,d,p) ∧ rd_entry0_sat_l(d,a,F) ∧
      rd_entry0_sat_l(i,B,Y) ∧ rd_entry0_sat_l(B,a,H)⟫

theorem gh_wide_align_delta {n} (q P D ζ p Y H F : Term n) :
    (ghWideAlign_m q P D ζ p Y H F).IsDelta0 :=
  .conj (fn0_delta_l ..) <| .conj (fn0_delta_l ..) <|
    .forallMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
      .conj (rd_entry0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <|
        .conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)

set_predicate GhWideCode / ghWideCode_m (w f g R z o e D P G ζ H F L p r B) in M :=
  ⟪∃ n ∈ w, ∃ Y ∈ L,
    GhWideAlign(n,P,D,ζ,p,Y,H,F) ∧ GhWideReads(w,f,g,R,z,o,e,D,P,G,p,r,Y,B)⟫

theorem gh_wide_code_delta {n} (w f g R z o e D P G ζ H F L p r B : Term n) :
    (ghWideCode_m w f g R z o e D P G ζ H F L p r B).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .conj (gh_wide_align_delta ..) (gh_wide_reads_delta ..)

include Z real idx zw ow zo oe rs in
theorem gh_wide_code_sub
    (gf : M.IsSetFunctionFromTo J G D w)
    (one : GhWideCode (M:=M) w f g R z o e D P G ζ H F L p r B)
    (two : GhWideCode (M:=M) w f g R z o e D P G ζ H F L p' r' B)
    (pf : Fn0_d n D p) (pf' : Fn0_d n' D p') :
    M.MemberSubset n n' := by
  obtain ⟨m,mw,Y,_,⟨pm,_,_⟩,left⟩ := one
  obtain ⟨_,_,Y',_,_,right⟩ := two
  obtain rfl := pf.domain_eq_l Z.1 pm
  intro i im
  obtain ⟨d,dh,idp⟩ := pf.2.1 i im
  obtain ⟨k,kw,dk⟩ := gf.2.2 d dh
  obtain ⟨b,_,ib,_⟩ := gh_wide_read_block Z real idx zw ow zo oe rs left right
    ((real.1.isOrdinal K).transitive n mw i im) dh kw idp dk
  exact (pf'.bound_l ib).1

include Z real idx zw ow ew zo ze oe rr rs pow in
set_option maxHeartbeats 2500000 in
theorem gh_wide_code_unique
    (gf : M.IsSetFunctionFromTo J G D w)
    (single : ∀ Y i j, M.mem Y P → M.mem i ζ → M.mem j ζ →
      Rd_entry_d Y i H → Rd_entry_d Y j H → i=j)
    (pair : ∀ d e k i, Rd_entry_d d k G → Rd_entry_d e k G →
      Rd_entry_d d i F → Rd_entry_d e i F → d=e)
    (one : GhWideCode (M:=M) w f g R z o e D P G ζ H F L p r B)
    (two : GhWideCode (M:=M) w f g R z o e D P G ζ H F L p' r' B) :
    p=p' ∧ r=r' := by
  obtain ⟨n,nw,Y,yl,⟨pf,yf,ok⟩,left⟩ := one
  obtain ⟨n',nw',Y',yl',⟨pf',yf',ok'⟩,right⟩ := two
  have one : GhWideCode w f g R z o e D P G ζ H F L p r B :=
    ⟨n,nw,Y,yl,⟨pf,yf,ok⟩,left⟩
  have two : GhWideCode w f g R z o e D P G ζ H F L p' r' B :=
    ⟨n',nw',Y',yl',⟨pf',yf',ok'⟩,right⟩
  obtain rfl := Z.1.eq_of_same_members n n' (fun i =>
    ⟨gh_wide_code_sub Z real idx zw ow zo oe rs gf one two pf pf' i,
      gh_wide_code_sub Z real idx zw ow zo oe rr gf two one pf' pf i⟩)
  refine ⟨?_,gh_wide_read_header Z real idx zw zo ze rr rs left right⟩
  apply pf.ext_l Z.1 pf'
  intro i im
  have iw := (real.1.isOrdinal K).transitive n nw i im
  obtain ⟨d,dh,a,az,V,vp,idp,da,iv,va⟩ := ok i im
  obtain ⟨d',_,a',az',V',vp',idp',da',iv',va'⟩ := ok' i im
  obtain ⟨k,kw,dk⟩ := gf.2.2 d dh
  obtain ⟨b,_,ib,bk⟩ := gh_wide_read_block Z real idx zw ow zo oe rs left right iw dh kw idp dk
  obtain rfl := (fn0_function_l K pf').1.2 i d' b idp' ib
  have sub := gh_wide_read_set Z real idx zw ew ze oe rs pow left right
    iw vp iv iv' (fn0_function_l K yf')
  have sup := gh_wide_read_set Z real idx zw ew ze oe rr pow right left
    iw vp' iv' iv (fn0_function_l K yf)
  obtain rfl := Z.1.eq_of_same_members V V' (fun y => ⟨sub y,sup y⟩)
  obtain rfl := single V a a' vp az az' va va'
  obtain rfl := pair d d' k a dk bk da da'
  exact ⟨d,idp,idp'⟩

#print axioms gh_wide_code_unique
end UltimateL.Intro.RankMarker
