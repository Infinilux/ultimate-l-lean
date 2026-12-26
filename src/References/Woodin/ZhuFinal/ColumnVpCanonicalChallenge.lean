import ColumnVpCanonicalLocalSteering
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/- Native steering theorem of Koellner--Woodin 5.13, its
one-challenge step. The challenge is an actual relation P on
relative degrees and auxiliary plays, not a host family.
The output is one fixed cone and one winner b; on each local
factor an actual continuous prestrategy works on its entire
degree basis. -/
theorem relative_canonical_challenge_prestra {w R S D P : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I) (ds : RelDegreeSpace R S D) :
    ∃ (b : Bool),∃ c G W,M.mem c R∧M.IsSetFunctionFromTo I G D W∧
      ∀z,M.mem z R→RelLe S c z→∀d,RelDegree R S z d→
      ∀F,Rd_entry_d d F G→∃U V T,Seed (M:=M) S z U∧La_d U F∧La_d U V∧Fseq_space_d I w w T∧M.IsSetFunctionFromTo I F d V∧
        (∀ν,M.mem ν V→M.IsSetFunctionFromTo I ν T w)∧
        (∀y y' ν ν' h n m m',Rd_entry_d y ν F→Rd_entry_d y' ν' F→M.mem n w→
          M.IsSetFunctionFromTo I h n w→TrackPrefixAgree (M:=M) n y y'→Rd_entry_d h m ν→Rd_entry_d h m' ν'→m=m')∧
        ∀y ν,Rd_entry_d y ν F→RelLe S z y→∀x,M.mem x d→Gm_follows_d I b w ν x→
          (if b then Rd_entry_d d x P else ¬Rd_entry_d d x P) := by
  obtain ⟨Q,B,L,H,base⟩ := steering_base_exists Z (S:=S) real.1
  obtain ⟨T,space⟩ := ZF.fseq_space_exists_l I Z real.1 w
  obtain ⟨E,num⟩ := gs_number_exists_l I Z real.1 space
  obtainₛ A,ar := ⟪r∈R | ∃x∈R,∃u∈R,TwoTracks(B,r,x,u)∧∃d∈D,RelDegree(R,S,r,d)∧rd_entry0_sat_l(d,x,P)⟫
  have win : ∃ (b : Bool),∃ σ,M.IsSetFunctionFromTo I σ T w ∧
      ∀r,M.mem r R→Gm_follows_d I b w σ r→(if b then M.mem r A else ¬M.mem r A) := by
    rcases (ad_iff_l I Z.1 real space).mp ad A (fun r ra=>((ar r).mp ra).1) with ⟨σ,sf,win⟩|⟨σ,sf,win⟩
    · exact ⟨true,σ,sf,win⟩
    · exact ⟨false,σ,sf,win⟩
  obtain ⟨b,σ,sf,win⟩ := win
  obtain ⟨c,cr,decode⟩ := gs_encode_l I Z real num.function sf
  obtain ⟨A0,As,Aturn⟩ := steering_turn_set Z w b
  obtain ⟨G,W,gf,gr⟩ := canonical_track_table Z (J:=A0) real ds base.clock base.code space sf
  refine ⟨b,c,G,W,cr,gf,?_⟩
  intro z zr cz d deg F ent
  obtain ⟨U,F',V,seed,fu,vu,ff,fam,fs,cont,lift⟩ := steering_canonical_local_family Z real base space num cr zr cz decode deg b As Aturn
  obtain rfl := canonical_track_family_unique Z (gr d F ent) fam
  refine ⟨U,V,T,seed,fu,vu,space,ff,fs,cont,?_⟩
  intro y ν yν zy x xd follow
  obtain ⟨r,u,rd,ur,zr',tracks,fol⟩ := lift y ν yν zy x xd follow
  obtain ⟨rr,rz⟩ := (deg r).mp rd
  obtain ⟨d',deg'⟩ := relative_degree Z R S r
  have eq : d=d' := (relative_degree_eq Z zr rr deg deg').mpr ⟨zr',rz⟩
  subst d'
  cases b with
  | true =>
    have ra := win r rr fol
    obtain ⟨_,x',x'r,u',u'r,tracks',d',d'D,deg',pay⟩ := (ar r).mp ra
    have eqd : d=d' := (relative_degree_eq Z zr rr deg deg').mpr ⟨zr',rz⟩
    have eqx := (two_tracks_split_unique Z base.code ((real.2 r).mp rr)
      ((real.2 x).mp ((deg x).mp xd).1) ((real.2 u).mp ur) ((real.2 x').mp x'r) ((real.2 u').mp u'r)
      tracks tracks').1
    exact eqd.symm ▸ eqx.symm ▸ pay
  | false =>
    intro pay
    exact win r rr fol ((ar r).mpr ⟨rr,x,((deg x).mp xd).1,u,ur,tracks,d,(ds d).mpr ⟨r,rr,deg'⟩,deg',pay⟩)

#print axioms relative_canonical_challenge_prestra
end UltimateL.RouteCol
