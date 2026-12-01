#import <UIKit/UIKit.h>
#ifdef BUBBLEPOP_VIEW_PROBE
#import "BubblePopView.h"
#endif

@interface ProbeAppDelegate : UIResponder <UIApplicationDelegate>
@end

@implementation ProbeAppDelegate
@end

@interface ProbeSceneDelegate : UIResponder <UIWindowSceneDelegate>
@property(nonatomic, strong) UIWindow *window;
@end

@implementation ProbeSceneDelegate
- (void)scene:(UIScene *)scene
    willConnectToSession:(UISceneSession *)session
                 options:(UISceneConnectionOptions *)options {
    (void)session;
    (void)options;
    if (![scene isKindOfClass:UIWindowScene.class]) {
        return;
    }

    self.window = [[UIWindow alloc] initWithWindowScene:(UIWindowScene *)scene];
    UIViewController *controller = [UIViewController new];
    controller.view.backgroundColor = UIColor.systemBackgroundColor;
#ifdef BUBBLEPOP_VIEW_PROBE
    NSURL *page = [NSBundle.mainBundle URLForResource:@"FirstPage" withExtension:@"html"];
    NSString *document = page ? [NSString stringWithContentsOfURL:page
                                                         encoding:NSUTF8StringEncoding
                                                            error:NULL] : nil;
    if (!document) {
        NSLog(@"Missing bundled FirstPage.html");
        return;
    }
    controller.view = [[BubblePopView alloc] initWithDocument:document];
#else
    UILabel *label = [UILabel new];
    label.text = @"Foafnaut iOS toolchain probe";
    label.font = [UIFont preferredFontForTextStyle:UIFontTextStyleBody];
    label.adjustsFontForContentSizeCategory = YES;
    label.translatesAutoresizingMaskIntoConstraints = NO;
    [controller.view addSubview:label];
    [NSLayoutConstraint activateConstraints:@[
        [label.centerXAnchor constraintEqualToAnchor:controller.view.centerXAnchor],
        [label.centerYAnchor constraintEqualToAnchor:controller.view.centerYAnchor]
    ]];
#endif
    self.window.rootViewController = controller;
    [self.window makeKeyAndVisible];
}
@end

int main(int argc, char *argv[]) {
    @autoreleasepool {
        return UIApplicationMain(argc, argv, nil, NSStringFromClass(ProbeAppDelegate.class));
    }
}
