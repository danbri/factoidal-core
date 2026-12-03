#import <UIKit/UIKit.h>

@interface BubblePopView : UIView
- (instancetype)initWithDocument:(NSString *)document;
/// The script session start sends dangerouslyPermitAudio: a real-time AudioContext of the page
/// starts with no user activation (Risk.audioWithoutActivation; the view prints a warning at
/// start). Default NO: the autoplay rule holds. Only an app that shows its own bundled page sets
/// it (owner, 2026-12-03; CLAUDE.md, "Our own app: audio with no tap"). Set it before the view
/// is in a window: the start request is sent at the first frame.
@property(nonatomic) BOOL permitAudioWithoutActivation;
@end
